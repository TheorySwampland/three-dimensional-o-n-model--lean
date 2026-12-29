module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Three

/-! # One and four marked sites around a transfer cycle -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle

/-- Four marks split the ordered cycle into four inserted transfer powers. -/
theorem word_four {n : ℕ} [NeZero n] {R : Type*} [Monoid R]
    (K : R) (X : ZMod n → R) {p q r s : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hlen : p+q+r+s = n)
    (hX : ∀ t : ZMod n, t ≠ 0 → t ≠ (p : ZMod n) → t ≠ ((p+q : ℕ) : ZMod n) →
      t ≠ ((p+q+r : ℕ) : ZMod n) → X t = 1) :
    word (fun t => X t*K) =
      X 0*K^p * X (p : ZMod n)*K^q * X ((p+q : ℕ) : ZMod n)*K^r *
        X ((p+q+r : ℕ) : ZMod n)*K^s := by
  have hpN : p < n := by omega
  have hpqN : p+q < n := by omega
  have hpqrN : p+q+r < n := by omega
  have hclean {j : ℕ} (hj : j < n) (hj₀ : j ≠ 0) (hjp : j ≠ p)
      (hjpq : j ≠ p+q) (hjpqr : j ≠ p+q+r) : X (j : ZMod n) = 1 := by
    refine hX _ (fun h => hj₀ ?_) (fun h => hjp ?_) (fun h => hjpq ?_) (fun h => hjpqr ?_)
    · simpa only [ZMod.val_natCast_of_lt hj, ZMod.val_zero] using congrArg ZMod.val h
    · simpa only [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hpN] using congrArg ZMod.val h
    · simpa only [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hpqN] using congrArg ZMod.val h
    · simpa only [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hpqrN] using congrArg ZMod.val h
  have hfirst := segment_marked K X (0 : ZMod n) hp fun j hj hjp => by
    rw [zero_add]
    exact hclean (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsecond := segment_marked K X (p : ZMod n) hq fun j hj hjq => by
    rw [← Nat.cast_add]
    exact hclean (by omega) (by omega) (by omega) (by omega) (by omega)
  have hthird := segment_marked K X ((p+q : ℕ) : ZMod n) hr fun j hj hjr => by
    rw [← Nat.cast_add]
    exact hclean (by omega) (by omega) (by omega) (by omega) (by omega)
  have hfourth := segment_marked K X ((p+q+r : ℕ) : ZMod n) hs fun j hj hjs => by
    rw [← Nat.cast_add]
    exact hclean (by omega) (by omega) (by omega) (by omega) (by omega)
  calc
    _ = segment (fun t => X t*K) 0 (p+q+r+s) := by
      rw [word_eq_segment]
      exact congrArg (segment (fun t => X t*K) 0) hlen.symm
    _ = _ := by
      rw [segment_add _ _ (p+q+r) s, segment_add _ _ (p+q) r, segment_add _ _ p q,
        zero_add, zero_add, zero_add, hfirst, hsecond, hthird, hfourth]
      simp only [mul_assoc]

variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [DecidableEq I]

theorem trace_four (K : Matrix I I ℂ) (X : ZMod n → Matrix I I ℂ) {p q r s : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hlen : p+q+r+s = n)
    (hX : ∀ t : ZMod n, t ≠ 0 → t ≠ (p : ZMod n) → t ≠ ((p+q : ℕ) : ZMod n) →
      t ≠ ((p+q+r : ℕ) : ZMod n) → X t = 1) :
    Matrix.trace (word fun t => X t*K) =
      Matrix.trace (X 0*K^p * X (p : ZMod n)*K^q * X ((p+q : ℕ) : ZMod n)*K^r *
        X ((p+q+r : ℕ) : ZMod n)*K^s) :=
  congrArg Matrix.trace (word_four K X hp hq hr hs hlen hX)

/-- Cyclicity of the trace permits the sole mark to be placed at any site. -/
theorem trace_one_at (K : Matrix I I ℂ) (X : ZMod n → Matrix I I ℂ) (a : ZMod n)
    (hX : ∀ t : ZMod n, t ≠ a → X t = 1) :
    Matrix.trace (word fun t => X t*K) = Matrix.trace (X a*K^n) := by
  rw [← trace_segment (fun t => X t*K) a]
  congr 1
  refine segment_marked K X a (NeZero.pos n) fun j hj hjn => hX _ ?_
  intro ha
  have hjz : (j : ZMod n) = 0 := add_left_cancel (ha.trans (add_zero a).symm)
  have hjv : j = 0 := by
    simpa only [ZMod.val_natCast_of_lt hjn, ZMod.val_zero] using congrArg ZMod.val hjz
  exact hj.ne' hjv

theorem trace_one (K : Matrix I I ℂ) (X : ZMod n → Matrix I I ℂ)
    (hX : ∀ t : ZMod n, t ≠ 0 → X t = 1) :
    Matrix.trace (word fun t => X t*K) = Matrix.trace (X 0*K^n) :=
  trace_one_at K X 0 hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle
end
