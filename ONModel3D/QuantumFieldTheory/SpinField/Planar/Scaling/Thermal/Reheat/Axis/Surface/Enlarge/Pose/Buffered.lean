module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Pose.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Subsequence

/-! Apply the six thermal projections along sequences approaching a fixed pose
and return the comparison to the original sampled sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge

open Filter MeasureTheory Critical StatisticalMechanics.PhaseDiagram UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer (sites sites_disjoint sites_mono)
open Equator.Contact.Outer.Entry.Reveal (seen)
open Opening (Transports)
open scoped Topology
open Equator.Contact.Outer (extend_pose pose_collar collarSites collarSites_bracket Comparison)
open Equator.Contact.Outer.Entry (seen_eq_information)
open Equator.Loop.Time
open Planar.Recovery.Plane.Contact (collarRegion collarInner collarOuter collarRing_isOpen
  collarRing_window exceptional)
open Planar.Recovery.Plane.Footprint (J)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {ω : ℕ → Circle × ℂ}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z a : ℕ → Spacing}
    {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Surface.Realization ρ β μ π g (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (ht : Tendsto t atTop atTop) (ha' : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    (hi : Opening.Expands r)
    {A B : Finset ℂ} {u v s : ℝ} {θ : Circle} {X Y : Set ℂ}

include r hS hβ ht ha' hω hi in
theorem buffered_comparison
    (hu : 0 < u) (hv : 0 < v)
    (hreg : ∀ i, s ∉ exceptional μ (collarRegion A B u v i))
    (hX : Sweep.Window X) (hY : Sweep.Window Y) (hx : IsOpen X) (hy : IsOpen Y)
    (hd : Disjoint X Y) :
    let F := rotation θ '' collarInner A u s
    let G := rotation θ '' collarInner B v s
    let P := rotation θ '' collarOuter A u s
    let Q := rotation θ '' collarOuter B v s
    Sweep.Window F → Sweep.Window G → Sweep.Window P → Sweep.Window Q →
    IsOpen P → IsOpen Q → closure F ⊆ P → closure G ⊆ Q → closure P ⊆ X → closure Q ⊆ Y →
    WindowComparison β t ω F G P Q θ := by
  intro F G P Q hF hG hP hQ hpo hqo hFP hGQ hPX hQY k hk hθ δ hδ
  obtain ⟨w,hw,hwθ,heq⟩ := extend_pose hω k hθ
  have hb : Tendsto (fun n => (a n).val * Real.exp (t n)) atTop (𝓝 1) :=
    (tendsto_const_nhds (x := (1:ℝ))).congr
      (fun n => by rw [ha' n,inv_mul_cancel₀ (Real.exp_ne_zero _)])
  obtain ⟨p,e,he,hp,hp'⟩ := pose_collar ht hw hwθ hb A B u v s
  have hT := buffered_transport r hS hβ hi hu hv he hp (collarSites_bracket hp') hreg
  have hT' (i : Fin 6) : Transports ρ β μ π g (fun n =>
      seen (collarSites (sites t w F) (sites t w G) (sites t w P) (sites t w Q) i n))
      (J μ (collarRegion A B u v i s)) := by
    simp_rw [seen_eq_information]
    exact hT i
  have hsep : Disjoint (closure (collarOuter A u s)) (closure (collarOuter B v s)) := by
    refine Set.disjoint_left.mpr fun x h₁ h₂ => ?_
    have h₁' : rotation θ x ∈ closure P := mem_closure_image (rotation θ).continuous.continuousAt h₁
    have h₂' : rotation θ x ∈ closure Q := mem_closure_image (rotation θ).continuous.continuousAt h₂
    exact Set.disjoint_left.mp hd (hPX h₁') (hQY h₂')
  have hJ := Entry.J_union r hS hβ.fine (collarRing_isOpen A u s) (collarRing_isOpen B v s)
    (collarRing_window A u s).bounded (collarRing_window B v s).bounded
    (hsep.mono (closure_mono Set.sdiff_subset) (closure_mono Set.sdiff_subset))
  obtain ⟨c,l,h⟩ := Entry.compare_windows (J := fun i => J μ (collarRegion A B u v i s)) r hS hβ
    ht ha' hw hF hG hP hQ hpo hqo hX hY hx hy hFP hGQ hPX hQY hd hT' hJ hδ
  refine ⟨c,l,Eventually.frequently ?_⟩
  filter_upwards [hk.eventually h] with i hi
  change Comparison (XY.freeState (β (k i))) δ c l (sites t ω F (k i)) (sites t ω G (k i))
    (sites t ω P (k i)) (sites t ω Q (k i))
  change Comparison (XY.freeState (β (k i))) δ c l (sites t w F (k i)) (sites t w G (k i))
    (sites t w P (k i)) (sites t w Q (k i)) at hi
  simpa only [sites,Lower.Contact.test,heq i] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge
end
