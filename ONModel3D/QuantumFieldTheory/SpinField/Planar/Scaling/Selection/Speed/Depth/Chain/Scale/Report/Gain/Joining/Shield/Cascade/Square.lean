module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Strip

/-! Cauchy and the quadratic norm for two square-integrable field observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Letter.Packet.Field.Annulus (Local Prediction within band)
open Recovery.Strong.Magnetic (info_mono)
open scoped RealInnerProductSpace

variable {P : FieldLaw 2} {r R : Spacing} {X Y U V Z F : Φ → ℝ}
    {a b η T : ℝ} {j : ℕ}

theorem scalar (hx : MemLp X 2 P.toMeasure) (hy : MemLp Y 2 P.toMeasure) :
    (∫ ω, X ω * Y ω ∂P.toMeasure) = ⟪hx.toLp X, hy.toLp Y⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx.coeFn_toLp,hy.coeFn_toLp] with ω h₁ h₂
  rw [h₁,h₂,Real.inner_apply,mul_comm]

theorem square (hx : MemLp X 2 P.toMeasure) :
    (∫ ω, X ω ^ 2 ∂P.toMeasure) = lpNorm X 2 P.toMeasure ^ 2 := by
  simp only [sq]
  rw [scalar hx hx,← sq,real_inner_self_eq_norm_sq,Lp.norm_toLp,toReal_eLpNorm]

theorem paired (hx : MemLp X 2 P.toMeasure) (hy : MemLp Y 2 P.toMeasure) :
    (∫ ω, X ω * Y ω ∂P.toMeasure) ≤ lpNorm X 2 P.toMeasure * lpNorm Y 2 P.toMeasure := by
  rw [scalar hx hy]
  exact (real_inner_le_norm _ _).trans_eq (by simp only [Lp.norm_toLp,toReal_eLpNorm])

theorem norm_rare (hf : MemLp F 2 P.toMeasure) (hu : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1)
    (he : (∫ ω, F ω ∂P.toMeasure) ≤ η) : lpNorm F 2 P.toMeasure ≤ Real.sqrt η := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← square hf]
  exact (integral_mono hf.integrable_sq (hf.integrable one_le_two)
    (fun ω => pow_le_of_le_one (hu ω).1 (hu ω).2 (by decide : (2:ℕ) ≠ 0))).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
