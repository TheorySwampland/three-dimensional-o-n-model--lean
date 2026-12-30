module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Outer.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Outer.Price

/-! The same displacement threshold works for every label on
the full exterior, including arbitrary unbounded sets of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Critical Uniqueness
open QFTInfra.Foundation
open Recovery (location)
open Wall.Separation (Window)
open Collar (table)
open Metric (ball)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed (IsBoundedObservable prediction prediction_smul)
open Equator.Rigid (Measured)
open Selection.Network.Eliminate (sampleMesh radius_limit)
open Selection.Network.Eliminate.Origin (Middle Signed)
open Selection.Network.Eliminate.Origin.Cap
open Boundary (centered)
open Density (Paid)
open Delete.Exterior (Motion)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s r δ : ℝ}
    {d : ℝ} {Γ : Type*} [AddCommGroup Γ] {l : Filter ℕ} {L : Filter (ℕ × ℕ)}
    {P : Fiber} [CompleteSpace P.E] {A : Frame P l} {H : Sector P Γ}
    {k : Label Γ} {m : ℕ} {D : Label Γ → Requirement P l u}
    {G : Motion P} {Y : H.Family (Ratio.frame A G) D}

theorem transported_outer (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p) (ht : 0 < t) (hd : 0 < d) :
    ∃ e > (0:ℝ), ∀ {δ : ℝ}, 0 < δ → δ < e →
      ∀ {m : ℕ}, Ready Y k m → 2*δ < Axial.far m → l ≤ atTop → L ≤ atTop.curry l →
      Fields Y → ∀ a : Γ,
        Dominates L (fun z => (table h (ball (center t) d) z.2)ᶜ) (fun _ => vacuum)
          (fun z => (inserted (transported Y k m t δ) z a).toMeasure) := by
  obtain ⟨b,hb,N,a,ha,C,hC,hN,hr,hf⟩ := Outer.radii h hν hS hp hw hd
  refine ⟨b/2,half_pos hb,?_⟩
  intro δ hδ he m hR hm hu hl hY x
  have hj : Tendsto Prod.snd L atTop :=
    (tendsto_snd.mono_left (hl.trans curry_le_prod)).mono_right hu
  have hn := h.strict.tendsto_atTop.mono_left hu
  refine Outer.dominates (M := fun z => transported Y k m t δ z x)
    h hν hC hj ht ha hN hr hf (transported_mass hR hn hδ hm hl hY t x) ?_
  exact Outer.transported_paid hR hn hδ hm hl (by linarith : 2*δ < b) t x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
