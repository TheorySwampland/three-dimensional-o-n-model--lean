module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Insert

/-! Average the exact telescoping identity over plans, then change the
root of each summand. The two signs correspond to insertion into the
old plan and deletion in reverse order from the common enlarged plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Update

variable {Ω I K : Type*} [MeasurableSpace Ω] [DecidableEq K]
    {U : Update Ω I K} {μ : Measure Ω} {r : ℕ}

structure Regular (U : Update Ω I K) (μ : Measure Ω) (r : ℕ) : Prop where
  order : ∀ᵐ ω ∂μ, U.Ordered r ω
  stationary : U.stage.Stationary μ r
  finite : U.stage.Finite μ r
  initial : ∀ σ, Integrable (fun ω => U.initial ω σ) μ

theorem Regular.telescope (h : U.Regular μ r) :
    mean μ U.final - mean μ U.initial = shiftSum r (U.stage.values μ) := by
  rw [← Stage.reroot h.stationary h.finite]
  funext σ
  let F (ω : Ω) := (∑ u ∈ box r, U.stage.outgoing ω u) σ
  have hf : Integrable F μ := by
    simp only [F, Finset.sum_apply]
    exact integrable_finsetSum _ fun _ hu => (Stage.outgoing_integral h.stationary h.finite hu σ).1
  have he : (fun ω => U.final ω σ) =ᵐ[μ] (fun ω => F ω + U.initial ω σ) := by
    filter_upwards [h.order] with ω ho
    exact congrFun (sub_eq_iff_eq_add.mp ho.telescope) σ
  simp only [mean, Pi.sub_apply]
  rw [integral_congr_ae he, integral_add hf (h.initial σ), add_sub_cancel_right]

end Update

theorem shiftSum_sub (r : ℕ) (W W' : Site → Observable) :
    shiftSum r (W - W') = shiftSum r W - shiftSum r W' := by
  funext σ
  simp only [shiftSum, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib]

theorem shiftSum_smul (r : ℕ) (a : ℝ) (W : Site → Observable) :
    shiftSum r (a • W) = a • shiftSum r W := by
  funext σ
  simp only [shiftSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

variable {Ω I K Ω' I' K' : Type*} [MeasurableSpace Ω] [DecidableEq K]
    [MeasurableSpace Ω'] [DecidableEq K'] {U : Update Ω I K} {U' : Update Ω' I' K'}
    {μ : Measure Ω} {μ' : Measure Ω'} {r : ℕ}

/-- The two stages may use separate order marks and separate plan spaces.
They need only agree on the mean of the common full table. -/
theorem compare (h : U.Regular μ r) (h' : U'.Regular μ' r)
    (he : mean μ U.final = mean μ' U'.final) :
    mean μ' U'.initial - mean μ U.initial =
      shiftSum r (U.stage.values μ - U'.stage.values μ') := by
  rw [shiftSum_sub, ← h.telescope, ← h'.telescope, he]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
