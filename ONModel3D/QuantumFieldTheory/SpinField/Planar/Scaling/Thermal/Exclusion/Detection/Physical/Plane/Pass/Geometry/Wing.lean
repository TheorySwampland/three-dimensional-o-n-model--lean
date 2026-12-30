module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Clear.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Reading.Regional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Geometry.Face

/-! A regular thickening of the punctured angular wall recovers
each fixed magnetic reading. It covers the ring and the remote
faces while staying a fixed distance from the central axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure Window)
open Wall.Separation.Patch (Reading Valid normalizedLaw)
open Stiffness.Markov (mirror reindex)
open Collar (table)
open Recovery (location)
open scoped Topology InnerProductSpace

local notation "Spin" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t w s a c δ : ℝ}
    {ι : Type*} {l : Filter ι} {U : Ultrafilter ι} {j : ι → ℕ}
    {X Y Z : ι → Reading} {M : ι → Pair}

open NonGaussian (betaChi)
open Wall (rim)
open Wall.Separation.Patch (Recovers Supported windows windows_supported)
open QFTInfra.Foundation

def wing (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :=
  (rim (boxAt t u n) : Set Site) \ face h t w s n

theorem wing_remote (h : Realizes ν S p u Q) (hw : 0 < w) (ht : 16*w < t)
    (ho : 5*w/2 < outsideRadius w s) (hi : outsideRadius w s < 3*w) :
    ∀ᶠ n in atTop, bandAt h t w s n ∪ wing h t w s n ⊆ table h (closedWall t w) n := by
  have ht' : 0 < t := by linarith
  have h₁ : insideRadius w 2 = w := by unfold insideRadius; ring
  have h₂ : outsideRadius w 2 = 2*w := by unfold outsideRadius; ring
  have hs := contained (s := 2) h hw ht (by linarith) (by linarith)
  rw [h₁] at hs
  filter_upwards [hs,face_small h ht' hw hi] with n hn hf x hx
  rcases hx with hb|hr
  · let y := location (Window.mesh h n) x
    have hc : ‖center t‖ = t := by rw [center,Pi.norm_single,Real.norm_of_nonneg ht'.le]
    have hd := abs_le.mp ((abs_norm_sub_norm_le y (center t)).trans
      (show ‖y - center t‖ ≤ 3*w by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp (hf hb.1)))
    change y ∈ closedWall t w
    refine ⟨by linarith only [hd.1,hc,ht,hw],by linarith only [hd.2,hc,ht,hw],.inr ?_⟩
    by_contra! hh
    exact hb.2 ⟨(mem_face.mp hb.1).1,hh.1,hh.2⟩
  refine hn ⟨.inl hr.1,fun hx => hr.2 ?_⟩
  have he : outsideRadius w 2 < outsideRadius w s := by linarith
  obtain ⟨h₀,h₁,h₂⟩ := mem_face.mp hx.1
  exact mem_face.mpr ⟨h₀,h₁.trans he,h₂.trans he⟩

theorem thick_table (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hj : Tendsto j (U : Filter ι) atTop) (ht : 0 < t) (hw : 0 < w) :
    ∃ V : Set (Point 2), closedWall t w ⊆ V ∧ V ⊆ openWall t w ∧
      Recovers h U j t (table h V ∘ j) (table h V ∘ j) := by
  let K := closedWall t w
  have hK : IsCompact K := closedWall_compact t w
  obtain ⟨ε,hε,he⟩ := hK.exists_thickening_subset_open (openWall_open t w) (closedWall_subset ht hw)
  have hu : (U.map j : Filter ℕ) ≤ atTop := hj
  have hp : Tendsto j (U : Filter ι) (U.map j : Filter ℕ) := tendsto_map
  have ha : Vanishing (Window.mesh h) := vanishing_reciprocal h.strict h.pos
  obtain ⟨s,⟨hn,hb⟩,hs,hs'⟩ :=
    (volume.dense_of_ae (Collar.stable hK hν ha hu)).exists_between hε
  let V := Metric.thickening s K
  have hv : V ⊆ openWall t w := (Metric.thickening_mono hs'.le _).trans he
  have h₁ : ∀ x ∈ V, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t :=
    fun _ hx => ⟨(hv hx).1.le,(hv hx).2.1.le⟩
  have h₂ : Supported h U j (table h V ∘ j) (windows h₁) :=
    windows_supported hS h₁ (.of_forall fun _ => Set.Subset.rfl)
  refine ⟨V,Metric.self_subset_thickening hs K,hv,?_⟩
  intro F δ hδ
  obtain ⟨G,hG⟩ := hb.exposure hu hs hn hν hS hQ (Set.Subset.rfl : V ⊆ V)
    F.test (fun _ => F.bound _) _ hδ
  exact ⟨G.pull (windows h₁),(h₂.decision G).and (hp.eventually hG)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
