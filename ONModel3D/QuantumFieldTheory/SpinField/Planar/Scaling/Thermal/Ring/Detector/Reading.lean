module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Obstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement.Normalize

/-! Low-charge exclusion from two separated magnetic window laws. All
heat estimates use the same recovered thermal direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Critical Filter MeasureTheory NonGaussian
open Delete (observe Cover)
open Delete.Bond (Sample)
open Thermal.Ring (radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hS : IsRawField S} {f : RealTest} {ι : Type*} {l : Filter ι}
    {B K k : ℕ} {v : Belt Sample B K} {N : ι → ℕ} {P : ι → Wall.Pair} {C d : ℝ}

/-- The auxiliary magnetic tests are invoked before choosing a dose
or the accuracy of the one-wall expansion. -/
theorem Separated.readings (h : Separated l B K N P)
    (hb : Bond.Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (ht : Current.BoundedTwist) (hC : 0 < C) (hflow : Dose.Transport.Flow ν k C)
    (hn : Tendsto N l atTop) (hs : v.spin = Prod.fst)
    (hv : ∀ n, v.law n = Delete.law K (radius B K n))
    (hg : ∀ᶠ i in l, Wall.Geometry (P i) B K (N i))
    (hc : ∃ A : ℝ, ∀ a > A, ∀ᶠ i in l, Cover (P i) B K (N i) d a)
    (hx : Tendsto (fun i => ∫ σ, (P i).X σ ∂Wall.vacuum) l (𝓝 0))
    (hr : ∀ e, ColourBounds l B K N P e) :
    ∃ m, Readings l v (Unit.T ν) N P m d := by
  obtain ⟨a,ha,hd⟩ := h.detect hr hs (fun n => congrFun (hv n) _)
  refine ⟨a,ha,hg,h.normalize,hd,hc,?_⟩
  exact Wall.moment_of_events (f := fun i => observe (P i) B K (N i))
    v.collar v.size hn ht hg hν hS hf (hb.onClusters hν hf) (fun _ he => he.2)
    (.of_forall fun M => hb.local_prediction hν hf ht hC hflow M 12 (by decide))
    (hb.smallEvents hν hf ht) hc hx

/-- A test on the original critical spin law. The two scalar cut
expectations replace the pointwise comparison after projection. -/
def SingularTest (u : ℕ → ℕ) (d : ℝ) : Prop :=
  ∃ (B K : ℕ) (α : Type) (w : Filter α) (j : α → ℕ) (P : α → Wall.Pair),
    8 < B ∧ 256 ≤ K ∧ w.NeBot ∧ Tendsto j w atTop ∧
    (∀ᶠ i in w, Wall.Geometry (P i) B K (u (j i))) ∧
    (∃ M, ∀ᶠ i in w, Delete.Source.Bound (P i) B K (u (j i)) d M) ∧
    Tendsto (fun i => ∫ σ, (P i).X σ ∂Wall.vacuum) w (𝓝 0) ∧
    Separated w B K (u ∘ j) P ∧ ∀ e, ColourBounds w B K (u ∘ j) P e

variable {u : ℕ → ℕ}

theorem SingularTest.wall (h : SingularTest u d)
    (hb : Bond.Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (ht : Current.BoundedTwist) (hC : 0 < C) (hflow : Dose.Transport.Flow ν k C)
    (hu : Tendsto u atTop atTop) : WallTest (Unit.T ν) u d := by
  obtain ⟨B,K,α,w,j,Q,hB,hK,hw,hj,hg,hm,hx,hs,hr⟩ := h
  have hn := hu.comp hj
  have hc := Delete.Source.cover_of_bound ht hn hg hm
  refine ⟨B,K,hB,hK,?_⟩
  intro v hv hv'
  obtain ⟨a,ha⟩ := hs.readings hb hν hf ht hC hflow hn hv hv' hg hc hx hr
  exact ⟨α,w,j,Q,a,hw,hj,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
