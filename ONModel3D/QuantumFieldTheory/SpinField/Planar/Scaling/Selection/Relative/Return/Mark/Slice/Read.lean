module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Coefficient
public import UniqueCFT.Analysis.Rigidity.Arc.Reading

/-! Scalar functionals on a finite algebra read genuine vectors of
the original test space. Multiplication by a parameter moves the
functional down by one order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Slice

open Module MvPowerSeries Reference.Action Reference.Action.Series Finset IsLocalRing
open UniqueCFT.Rigidity.Arc (Jet read_box)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (maximal_series)

variable {ι B : Type} [Fintype ι] [CommRing B] [Algebra ℝ B]
    {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (φ : MvPowerSeries ι ℝ →ₐ[ℝ] B) {M n : ℕ}
    (ht : maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom)

def read (M : ℕ) (L : Dual ℝ B) (x : Series ι E) : E :=
  ∑ d ∈ Jet.box ι M, L (∏ i, φ (X i) ^ d i) • term d x

theorem read_add (L : Dual ℝ B) (x y : Series ι E) :
    read φ M L (x+y) = read φ M L x + read φ M L y := by
  simp only [read,map_add,smul_add,sum_add_distrib]

theorem read_sub (L : Dual ℝ B) (x y : Series ι E) :
    read φ M L (x-y) = read φ M L x - read φ M L y := by
  simp only [read,map_sub,smul_sub,sum_sub_distrib]

theorem read_sum {σ : Type*} (L : Dual ℝ B) (x : σ → Series ι E) (s : Finset σ) :
    read φ M L (∑ i ∈ s, x i) = ∑ i ∈ s, read φ M L (x i) := by
  simp only [read,map_sum,Finset.smul_sum]
  rw [sum_comm]

theorem read_linear [DecidableEq ι] (L : Dual ℝ B) (A : E →ₗ[ℝ] V) (x : Series ι E) :
    read φ M L (linear A x) = A (read φ M L x) := by
  simp only [read,term_linear,map_sum,map_smul]

include ht in
theorem dual (L : Dual ℝ B) (J : Dual ℝ E) (x : Series ι E) :
    J (read φ M L x) = L (φ (evaluate J x)) := by
  rw [read,read_box φ ht,map_sum,map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [map_smul,smul_eq_mul,← Algebra.smul_def,map_smul,smul_eq_mul,evaluate_coeff,mul_comm]

def move (L : Dual ℝ B) (a : B) : Dual ℝ B :=
  L.comp (Algebra.lmul ℝ B a)

theorem move_apply (L : Dual ℝ B) (a b : B) : move L a b = L (a*b) := rfl

include ht in
theorem read_smul [DecidableEq ι] (L : Dual ℝ B) (f : MvPowerSeries ι ℝ) (x : Series ι E) :
    read φ M L (f • x) = read φ M (move L (φ f)) x := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro J
  rw [map_sub,dual φ ht,dual φ ht,evaluate_smul,map_mul,move_apply,sub_self]

omit [Fintype ι]

def Order (n : ℕ) (L : Dual ℝ B) : Prop :=
  ∀ f ∈ maximalIdeal (MvPowerSeries ι ℝ)^n, L (φ f) = 0

theorem order_move {L : Dual ℝ B} (hl : Order φ (n+1) L) {f : MvPowerSeries ι ℝ}
    (hf : constantCoeff f = 0) : Order φ n (move L (φ f)) := by
  intro g hg
  rw [move_apply,← map_mul]
  apply hl
  rw [pow_succ']
  exact Ideal.mul_mem_mul (maximal_series.mpr hf) hg

include ht in
theorem order_top (L : Dual ℝ B) : Order φ (M+1) L := by
  intro f hf
  rw [show φ f = 0 from ht hf,map_zero]

theorem order_zero {L : Dual ℝ B} (hl : Order φ 0 L) (f : MvPowerSeries ι ℝ) :
    L (φ f) = 0 :=
  hl f (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Slice
end
