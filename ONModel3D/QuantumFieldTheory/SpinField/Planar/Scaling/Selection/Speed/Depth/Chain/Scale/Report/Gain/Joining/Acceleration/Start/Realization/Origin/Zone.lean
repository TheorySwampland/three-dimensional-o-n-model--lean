module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Bulk

/-! Identify the full Euclidean bulk domain and the physical smooth domain, including all point holes and the remote spherical tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin

open Network Network.Flow
open scoped Classical Topology


open Network.Flow.Room (Enclosure socket slot_eq)
open Network.Flow.Joint.Density (pointSet indexed)
open Network.Volume (Space)
open Letter.Period.Magnetic.Insertion.Clip (smooth original index tail body whole)
open MeasureTheory
open QFTInfra.Foundation (Point)

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {w : Flow.Family}
    {q : Flow.Sphere} {y : Space}

theorem zone (hp : G.period = F.period) :
    (w,y) ∈ Transfer.Bulk.domain G T ↔
      WithLp.ofLp y ∈ smooth F T (original w).unit Set.univ := by
  have hu (i : pointSet w) : (original w).unit i = socket (slot w (Nat.pair i.val 0)) :=
    congrArg socket (slot_eq w (index w i) 0).symm
  have he (s : Flow.Sphere) : G.pit T s = F.pit T s := by
    change (G.period^(T.core+T.hollow))⁻¹ * s.2.val = (F.period^(T.core+T.hollow))⁻¹ * s.2.val
    rw [hp]
  constructor
  · intro h
    refine ⟨Set.mem_univ _,fun i => ?_⟩
    rw [hu,← he]
    exact h.2 i.val (indexed.mp i.property)
  intro h
  refine ⟨?_,fun i hi => ?_⟩
  · change QFTInfra.Foundation.radius (WithLp.ofLp y - WithLp.ofLp y) < 1 * G.period^T.hollow
    rw [sub_self,one_mul,show QFTInfra.Foundation.radius (0 : Point 2) = 0 by simp [QFTInfra.Foundation.radius]]
    exact pow_pos G.period_pos _
  have hi' := h.2 ⟨i,indexed.mpr hi⟩
  rw [hu,← he] at hi'
  exact hi'

theorem within_tail (hp : G.period = F.period) (hf : Fit F)
    (hw : Enclosure F w q) (hy : WithLp.ofLp y ∈ tail F T q) :
    (w,y) ∈ Transfer.Bulk.domain G T := by
  rw [zone hp,whole T hf hw]
  exact Or.inr hy

theorem transfer_integral {E : Set (Point 2)} (f : Point 2 → ℝ) (h : IntegrableOn f E) :
    IntegrableOn (fun z : Space => f (WithLp.ofLp z)) (WithLp.ofLp ⁻¹' E : Set Space) ∧
    (∫ z : Space in WithLp.ofLp ⁻¹' E, f (WithLp.ofLp z)) = ∫ x in E, f x :=
  ⟨((PiLp.volume_preserving_ofLp (Fin 3)).integrableOn_comp_preimage
    (MeasurableEquiv.toLp 2 (Point 2)).symm.measurableEmbedding).mpr h,
    (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Point 2)).symm.measurableEmbedding f E⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end
