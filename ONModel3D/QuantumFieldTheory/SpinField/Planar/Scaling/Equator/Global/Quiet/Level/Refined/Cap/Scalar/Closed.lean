module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Extension

/-! To test the sector it suffices to propagate generators by
small positive angles. The full real modular orbit then preserves
their closed complex span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Set UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set H} {K : Submodule ℂ H} {x : H}

def generated (S : Set H) := (Submodule.span ℂ S).topologicalClosure

theorem basic (hx : x ∈ S) : x ∈ generated S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span hx)

theorem map_generated (L : H →L[ℂ] H) (hK : IsClosed (K : Set H))
    (h : ∀ x ∈ S, L x ∈ K) (hx : x ∈ generated S) : L x ∈ K := by
  have hs : Submodule.span ℂ S ≤ K.comap L.toLinearMap :=
    Submodule.span_le.mpr (fun z hz => h z hz)
  exact closure_minimal (s := (Submodule.span ℂ S : Set H))
    (t := L ⁻¹' (K : Set H)) (fun _ hz => hs hz) (hK.preimage L.continuous) hx

variable [CompleteSpace H] {M : VonNeumannAlgebra H} {Ω : H} {U : Motion H}
    {Y : H →L[ℂ] H} {X : Set (ℝ → H)}

def Angles (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (S : Set H) : Prop :=
  ∀ x ∈ S, ∃ a : ℝ, 0 < a ∧ ∀ s ∈ Ioc (0:ℝ) a, ∃ y ∈ generated S,
    Reach (fun t => unitary (standard h h') t) x y s

theorem Angles.preserves {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    (ha : Angles h h' S) (t : ℝ) (x : H) (hx : x ∈ generated S) :
    unitary (standard h h') t x ∈ generated S := by
  let V := fun r => (unitary (standard h h') r).toLinearIsometry
  have hc : IsClosed (generated S : Set H) := isClosed_closure
  let : CompleteSpace (generated S) := hc.completeSpace_coe
  refine map_generated (V t).toContinuousLinearMap hc ?_ hx
  intro z hz
  obtain ⟨a,hp,hr⟩ := ha z hz
  obtain ⟨w,_,hw⟩ := hr a ⟨hp,le_rfl⟩
  exact (propagate (K := generated S) (U := V) (fun _ => motion_zero ..) hw hp le_rfl
    (fun s hs => hr s ⟨hs.1,hs.2.le⟩)).1 t

theorem Angles.preparation {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    (ha : Angles h h' S) (hm : conjugate U M = M) (hu : U Ω = Ω)
    (he : ∀ z ∈ S, center Ω U z ∈ Gap.initial X)
    (hy : Y ∈ M.commutant) (hx : ‖Y Ω‖ = 1) (hz : star Y (Y Ω) ∈ generated S) :
    Gap.average h h' U Y ∈ Gap.initial X := by
  have hc : IsClosed (generated S : Set H) := isClosed_closure
  let : CompleteSpace (generated S) := hc.completeSpace_coe
  rw [← centered h h' hm hu hy hx]
  exact map_generated _ (K := Gap.initial X) isClosed_closure he
    (start_mem h h' ha.preserves hy hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
