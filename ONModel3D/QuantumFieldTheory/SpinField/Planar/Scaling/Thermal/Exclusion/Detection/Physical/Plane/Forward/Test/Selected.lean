module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Cancel

/-! Forecast error on the original lattice under the normalized
pair law. The remote selector may have any finite alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

variable {I : Finset Site} {L B K A Y : Set Site} {P : Pair} {d M : ℝ}
    {S T : Type} [Fintype S] [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    {Z : S → Reading} {g : Patch.Spin → T} {F : T → Reading}

def trialError (P : Pair) (L B K : Set Site) (Z : S → Reading) (X : Reading) :=
  ∑ s, |(∫ σ, Z s σ * X σ ∂(normalizedLaw (fieldMeasure P)).toMeasure) -
    sourceScale P * ∫ σ, report L B K (fun τ => unitSource P τ * Z s τ) X σ ∂vacuum|

theorem Layout.selected (h : Layout I L B K A) (hm : 0 < ((fieldMeasure P).mass : ℝ))
    (hu : DependsOn (unitSource P) (I : Set Site))
    (ho : Oracle A K Y Z d) (hz : Split Z) (hw : ∀ s, DependsOn (Z s) (I : Set Site)ᶜ)
    (hY : Y ⊆ B) (hM : 0 < M)
    (hg : Measurable g) (hy : DependsOn g Y) (hf : ∀ i, Valid (F i))
    (hl : ∀ i, DependsOn (F i) L) :
    let v := refresh I (unitSource P)
    let c := sourceScale P
    trialError P L B K Z (Forward.select g F) ≤
      M*d + 2*(c * ∫ σ, v σ * above M c v σ ∂vacuum) := by
  let U := unitSource P
  let c := sourceScale P
  let X := Forward.select g F
  let G s i := residual I L B K U (Z s) (F i)
  have hc : 0 < c := by unfold c sourceScale; positivity
  have hv : Valid U := unit_valid P
  have hi := ho.center (F := G) hz hg hy hc hM (refresh_valid I hv)
    ((refresh_rim hv hu).mono h.band)
    (fun s i => residual_measurable _ _ _ _ hv (hz.1 s) (hf i))
    (fun s i => h.local_score hv hu _ (hf i) (hl i))
    (fun s i => residual_bound _ _ _ _ hv (hz.1 s) (hf i))
    (fun s i _ hy' hd => h.cancel hv (hz.1 s) (hf i) hy' (hw s) (hl i) hd)
  refine le_trans (le_of_eq ?_) hi
  unfold trialError
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he := h.select hv (hz.1 s) (hw s) hg (hy.mono hY) hf hl
  have hr (σ) : unitSource P σ * (Z s σ * X σ) = U σ * Z s σ * X σ := (mul_assoc ..).symm
  rw [normalized_source hm,← mul_sub,abs_mul,abs_of_pos hc]
  change c * |(∫ σ, unitSource P σ * (Z s σ * X σ) ∂vacuum) - _| = _
  simp_rw [hr]
  exact congrArg (c * ·) (congrArg abs he.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
