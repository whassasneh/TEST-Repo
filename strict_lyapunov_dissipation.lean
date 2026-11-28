structure DampedPhotonicState where
  gamma : Int
  vel_sq : Int
  dE_dt : Int

def is_passive_damped (s : DampedPhotonicState) : Prop :=
  s.dE_dt = -(s.gamma * s.vel_sq)

theorem strict_lyapunov_dissipation
    (s : DampedPhotonicState)
    (h_passive : is_passive_damped s)
    (h_gamma : s.gamma > 0)
    (h_moving : s.vel_sq > 0) :
    s.dE_dt < 0 := by
  rw [h_passive]
  have h_prod : s.gamma * s.vel_sq > 0 :=
    Int.mul_pos h_gamma h_moving
  show -(s.gamma * s.vel_sq) < 0
  exact Int.lt_of_add_lt_add_right
    (b := s.gamma * s.vel_sq) (by
      rw [Int.add_right_neg, Int.zero_add]
      exact h_prod)
