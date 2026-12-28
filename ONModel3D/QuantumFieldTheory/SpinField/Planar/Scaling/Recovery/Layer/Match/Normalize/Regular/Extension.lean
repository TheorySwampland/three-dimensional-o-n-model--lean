module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Regular.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Table
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

/-! Homogeneous extension of the stabilized signal to an extra
real coordinate. Strict positivity holds away from the origin,
including on the equator of the auxiliary sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Regular

variable {I J : Type} [Fintype I] [Fintype J] {t : ℝ}

abbrev Input (I J : Type) := ℝ × (Slot I J → ℝ)

def square (t : ℝ) (x : Input I J) :=
  (t * x.1)^2 + ∑ i, weight I J t i * (x.2 i)^2

def extension (t : ℝ) (x : Input I J) : I → ℝ :=
  fun i => main x.2 i / Real.sqrt (square t x)

theorem recover (t : ℝ) (x : Slot I J → ℝ) :
    extension t (1,x) = read t x := by
  funext i
  simp only [extension,read,square,mul_one,scale,size]

omit [Fintype I] in
theorem weight_pos (ht : 0 < t) (i : Slot I J) : 0 < weight I J t i := by
  rcases i with i | ⟨j,k⟩
  · exact sq_pos_of_pos ht
  have hj : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨j⟩)
  change 0 < (2*(Fintype.card J:ℝ))⁻¹
  positivity

theorem square_pos (ht : 0 < t) (x : Input I J) (hx : x ≠ 0) :
    0 < square t x := by
  have hw (i : Slot I J) (_ : i ∈ Finset.univ) :
      0 ≤ weight I J t i * (x.2 i)^2 :=
    mul_nonneg (weight_nonneg I J t i) (sq_nonneg _)
  by_cases h : x.1 = 0
  · have hn : ∃ i, x.2 i ≠ 0 := by
      by_contra! he
      exact hx (Prod.ext h (funext he))
    obtain ⟨i,hi⟩ := hn
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      ((mul_pos (weight_pos ht i) (sq_pos_of_ne_zero hi)).trans_le
        (Finset.single_le_sum hw (Finset.mem_univ i)))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero ht.ne' h))
    (Finset.sum_nonneg hw)

theorem square_smul (t s : ℝ) (x : Input I J) :
    square t (s • x) = s^2 * square t x := by
  simp only [square,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ => by ring)

theorem constant (t : ℝ) {s : ℝ} (hs : 0 < s) (x : Input I J) :
    extension t (s • x) = extension t x := by
  funext i
  rw [extension,extension,square_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
  change s * main x.2 i / (s * _) = _
  exact mul_div_mul_left _ _ hs.ne'

theorem smooth (ht : 0 < t) (x : Input I J) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (extension t) x := by
  have hd : ContDiff ℝ 2 (square (I := I) (J := J) t) := by unfold square; fun_prop
  rw [contDiffAt_pi]
  intro i
  exact ((contDiffAt_apply ℝ (fun _ => ℝ) (.inl i : Slot I J) x.2).comp x contDiffAt_snd).div
    (hd.contDiffAt.sqrt (square_pos ht x hx).ne') (Real.sqrt_pos.mpr (square_pos ht x hx)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Regular
end
