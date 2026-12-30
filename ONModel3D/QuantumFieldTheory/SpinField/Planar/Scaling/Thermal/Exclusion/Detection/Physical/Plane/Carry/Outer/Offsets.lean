module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Outer.Result

/-! The two offsets can vary independently in one open square.
Use half the radius for the intermediate wall and absorb the
change of midpoint in the other half. -/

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

theorem transported_box (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p) (ht : 0 < t) (hd : 0 < d) :
    ∃ e > (0:ℝ), ∀ {x y : ℝ}, x ∈ Set.Ioo 0 e → y ∈ Set.Ioo 0 e →
      ∀ {m : ℕ}, Ready Y k m → 2*((x+y)/2) < Axial.far m → l ≤ atTop → L ≤ atTop.curry l →
      Fields Y → ∀ a : Γ,
        let Z := transported Y k m (t+(x-y)/2) ((x+y)/2)
        (∀ᶠ z in L, DependsOn (Z z a).source (table h (ball (center t) d) z.2)) ∧
        Dominates L (fun z => (table h (ball (center t) d) z.2)ᶜ) (fun _ => vacuum)
          (fun z => (inserted Z z a).toMeasure) := by
  obtain ⟨b,hb,N,a,ha,C,hC,hN,hr,hf⟩ := Outer.radii h hν hS hp hw (half_pos hd)
  let e := min (b/2) (min (d/4) t)
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,he,?_⟩
  rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩ m hR hm hu hl hY z
  let v := t+(x-y)/2
  let r := (x+y)/2
  have h₁ : e ≤ b/2 := min_le_left ..
  have h₂ : e ≤ d/4 := (min_le_right ..).trans (min_le_left ..)
  have h₃ : e ≤ t := (min_le_right ..).trans (min_le_right ..)
  have hv : 0 < v := by unfold v; linarith
  have h₄ : 0 < r := by unfold r; positivity
  have h₅ : 2*r < d/2 := by unfold r; linarith
  have h₆ : 2*r < b := by unfold r; linarith
  have hj : Tendsto Prod.snd L atTop :=
    (tendsto_snd.mono_left (hl.trans curry_le_prod)).mono_right hu
  have hn := h.strict.tendsto_atTop.mono_left hu
  have hnear : ball (center v) (d/2) ⊆ ball (center t) d := by
    intro w hw
    have hdist : dist (center v) (center t) ≤ d/2 := by
      rw [center_distance,Real.dist_eq,abs_le]
      unfold v
      constructor <;> linarith
    exact Metric.mem_ball.mpr ((dist_triangle _ _ _).trans_lt
      ((add_lt_add_of_lt_of_le (Metric.mem_ball.mp hw) hdist).trans_eq (add_halves d)))
  have h₇ := Outer.dominates (M := fun i => transported Y k m v r i z)
    h hν hC hj hv ha hN hr hf (transported_mass hR hn h₄ hm hl hY v z)
      (Outer.transported_paid hR hn h₄ hm hl h₆ v z)
  exact ⟨(transported_support h hR hu h₄ hm hl hv h₅ z).mono
    (fun _ h' => h'.mono (Set.preimage_mono hnear)),
    h₇.smaller (.of_forall fun _ => Set.compl_subset_compl.mpr (Set.preimage_mono hnear))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
