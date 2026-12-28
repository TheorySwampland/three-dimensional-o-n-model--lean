module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave.Shape

/-! Periodization of the integer profile and comparison with a
constant bias after a change of gauge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave

variable {q : ℕ} [NeZero q]

def turn (t : ZMod (2*q)) := side q t.val

def profile (t : ZMod (2*q)) : ℤ := level q t.val

def forward (t : ZMod (2*q)) : ℤ := advance q t.val

theorem successor (t : ZMod (2*q)) :
    ((t+1).val = t.val+1) ∨ ((t+1).val = 0 ∧ t.val+1 = 2*q) := by
  have hq := NeZero.pos q
  rw [ZMod.val_add,ZMod.val_one'' (by omega : 2*q ≠ 1)]
  rcases (Nat.succ_le_of_lt t.val_lt).eq_or_lt with h|h
  · exact .inr ⟨by rw [show t.val+1=2*q from h,Nat.mod_self],h⟩
  · exact .inl (Nat.mod_eq_of_lt h)

theorem profile_add (t : ZMod (2*q)) : profile (t+1) = level q (t.val+1) := by
  unfold profile
  rcases successor t with h|⟨h,h'⟩
  · rw [h]
  · rw [h,h',level_end,level_start]

theorem distance_step (t : ZMod (2*q)) : |profile (t+1) - profile t| ≤ 1 := by
  rw [profile_add]
  exact increment _ _

theorem forward_pin (t : ZMod (2*q)) (ht : turn t = none ∨ turn (t+1) = none) :
    forward t = 0 := by
  rcases ht with h|h
  · exact pinned_left h
  · rcases successor t with h₁|⟨_,h₁⟩
    · rw [turn,h₁] at h
      exact pinned_right h
    · exact pinned_end h₁

theorem forward_free (t : ZMod (2*q)) {i j : Bool} (hi : turn t = some i)
    (hj : turn (t+1) = some j) :
    i = j ∧ forward t = if i then -(profile (t+1) - profile t)
      else profile (t+1) - profile t := by
  rw [profile_add]
  rcases successor t with h|⟨h,_⟩
  · rw [turn,h] at hj
    exact same hi hj
  · simp [turn,h,side] at hj

def speed (q : ℕ) (μ : ℝ) := μ * ((q-2:ℕ) : ℝ) / q

def gauge (μ : ℝ) (t : ZMod (2*q)) : ℝ :=
  μ * (path q t.val : ℝ) - speed q μ * t.val

theorem gauge_step (μ : ℝ) (t : ZMod (2*q)) :
    μ * (forward t : ℝ) = speed q μ + (gauge μ (t+1) - gauge μ t) := by
  unfold forward advance gauge
  rcases successor t with h|⟨h,h'⟩
  · rw [h]
    push_cast
    ring
  · have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have ht : (t.val:ℝ) + 1 = 2 * q := by exact_mod_cast h'
    rw [h,h',path_start,path_end]
    push_cast
    rw [show (t.val:ℝ) = 2 * (q:ℝ) - 1 by linarith only [ht]]
    unfold speed
    field_simp
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave
end
