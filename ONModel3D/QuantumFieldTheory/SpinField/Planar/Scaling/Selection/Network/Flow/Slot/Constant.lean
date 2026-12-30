module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Forward

/-! Constant stationary coefficients are ordinary real scalars. A zero-dimensional chart realizes this case without a choice of representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ

namespace Constant

abbrev base : Empty → MvPowerSeries Empty ℝ := 0
abbrev Ring := Separated.Quotient base 0
def constants (R : Type) [CommRing R] [Algebra ℝ R] : ℝ →+* R := algebraMap ℝ R

abbrev embed := constants Ring
abbrev Space := Empty → ℝ

private theorem scalar_one {R : Type} [CommRing R] [Algebra ℝ R] (x : ℝ) :
    x • (1 : R) = algebraMap ℝ R x := by rw [Algebra.smul_def,mul_one]

theorem coefficient (f : Space → ℝ) : sample base 0 f = embed (f 0) := by
  have he : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
  conv_lhs => rw [he,sample_const]
  exact scalar_one (R := Ring) _

theorem residue (x : ℝ) :
    Separated.residue (M := 0) (F := base) (fun i => i.elim) (embed x) = x := by
  rw [← coefficient (fun _ => x),sample_zero]

theorem weak {x : ℕ → ℝ} (hx : ∃ C : ℝ, ∀ n, |x n| ≤ C) :
    WeakBound (fun n => embed (x n)) := by
  obtain ⟨C,hC⟩ := hx
  intro μ
  refine ⟨C * |μ 1|,fun n => ?_⟩
  have he : embed (x n) = x n • (1 : Ring) := (scalar_one (R := Ring) _).symm
  change |μ (embed (x n))| ≤ _
  rw [he,map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hC n) (abs_nonneg _)

variable {κ : Type} [Fintype κ]
local notation "V" => (κ → ℝ)

theorem form (L : Space → V →L[ℝ] ℝ) (v : V) :
    Grid.form base 0 L (fun i => embed (v i)) = embed (L 0 v) := by
  have he : L = fun _ => L 0 := funext fun x => congrArg L (Subsingleton.elim x 0)
  have hv : Grid.vector base 0 (fun _ => v) = fun i => embed (v i) :=
    funext fun i => coefficient (fun _ => v i)
  conv_lhs => rw [he,← hv]
  have hL : AnalyticAt ℝ (fun _ : Space => L 0) 0 := analyticAt_const
  rw [← Grid.sample_form base 0 hL analyticAt_const,coefficient]

theorem block (A : Space → V →L[ℝ] V) (v : V) (i : κ) :
    Grid.block base 0 A (fun j => embed (v j)) i = embed (A 0 v i) :=
  form (fun z => (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).comp (A z)) v

end Constant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
