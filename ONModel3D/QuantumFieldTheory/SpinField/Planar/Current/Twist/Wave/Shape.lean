module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold.Screen

/-! The phase travels up for q−2 bonds and then travels down for
q−2 bonds. At each turning plane, the two incident time bonds have
zero increment. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave

def side (q t : ℕ) : Option Bool :=
  if t = 0 ∨ t = q then none else some (decide (q < t))

def rise (q t : ℕ) : ℕ := min (q - 2) (t - 1)

def fall (q t : ℕ) : ℕ := min (q - 2) (t - q - 1)

def level (q t : ℕ) : ℤ := (rise q t : ℤ) - fall q t

def path (q t : ℕ) : ℤ := (rise q t : ℤ) + fall q t

def advance (q t : ℕ) : ℤ := path q (t+1) - path q t

variable {q t : ℕ}

theorem side_none : side q t = none ↔ t = 0 ∨ t = q := by
  simp [side]; tauto

theorem side_some {i : Bool} : side q t = some i ↔
    t ≠ 0 ∧ t ≠ q ∧ decide (q < t) = i := by
  by_cases h : t = 0 ∨ t = q
  · rcases h with h|h <;> simp [side,h]
  · simp [side,(not_or.mp h).1,(not_or.mp h).2]

theorem level_bounds (q t : ℕ) : 0 ≤ level q t ∧ level q t ≤ q := by
  unfold level rise fall
  omega

theorem increment (q t : ℕ) : |level q (t+1) - level q t| ≤ 1 := by
  unfold level rise fall
  rw [abs_le]
  omega

theorem level_start (q : ℕ) : level q 0 = 0 := by simp [level,rise,fall]

theorem level_end (q : ℕ) : level q (2*q) = 0 := by unfold level rise fall; omega

theorem path_start (q : ℕ) : path q 0 = 0 := by simp [path,rise,fall]

theorem path_end (q : ℕ) : path q (2*q) = 2 * ((q-2:ℕ):ℤ) := by
  unfold path rise fall
  omega

theorem pinned_left (h : side q t = none) : advance q t = 0 := by
  rw [side_none] at h
  unfold advance path rise fall
  omega

theorem pinned_right (h : side q (t+1) = none) : advance q t = 0 := by
  rw [side_none] at h
  unfold advance path rise fall
  omega

theorem pinned_end (h : t+1 = 2*q) : advance q t = 0 := by
  unfold advance path rise fall
  omega

theorem same {i j : Bool} (hi : side q t = some i) (hj : side q (t+1) = some j) :
    i = j ∧ advance q t =
      if i then -(level q (t+1) - level q t) else level q (t+1) - level q t := by
  rw [side_some] at hi hj
  rcases hi with ⟨_,_,rfl⟩
  rcases hj with ⟨_,hq,rfl⟩
  unfold advance path level rise fall
  by_cases ht : q < t
  · simp only [decide_eq_true ht,decide_eq_true (show q < t+1 by omega),↓reduceIte]
    exact ⟨trivial,by omega⟩
  · simp only [decide_eq_false ht,decide_eq_false (show ¬ q < t+1 by omega),
      Bool.false_eq_true,↓reduceIte]
    exact ⟨trivial,by omega⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave
