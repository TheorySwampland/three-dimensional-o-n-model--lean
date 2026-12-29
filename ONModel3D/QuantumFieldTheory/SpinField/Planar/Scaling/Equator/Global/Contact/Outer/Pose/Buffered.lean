module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Subsequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Buffer

/-! Allow a positive buffer in both localizations of each transported projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter MeasureTheory Critical StatisticalMechanics UniqueCFT.Entropy
open Plane.Bridge (Config)
open Recovery.Plane (Realization Transports)
open Plane (layer block)
open Channel (Via)
open Recovery.Strong.Mesh (field)
open Entry.Reveal (seen)
open Recovery.Plane.Contact (collarRegion collarInner collarOuter collarRing_isOpen
  collarRing_window exceptional)
open Recovery.Plane.Footprint (J)
open NonGaussian (betaChi)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {ω : ℕ → Circle × ℂ}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {d : ℝ} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ht : Tendsto t atTop atTop) (ha' : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    {A B : Finset ℂ} {u v s : ℝ} {θ : Circle} {X Y : Set ℂ}

include r hν hS ha hlim hμ ht ha' hω in
theorem buffered_comparison
    (hu : 0 < u) (hv : 0 < v)
    (hreg : ∀ i, s ∉ exceptional μ (collarRegion A B u v i))
    (hlo : ∀ D, IsOpen D → InnerReach r D)
    (hhi : ∀ i w, s < w → ∃ p ∈ Set.Ioo s w,
      BufferedLimit r (collarRegion A B u v i p) (collarRegion A B u v i w))
    (hX : Sweep.Window X) (hY : Sweep.Window Y) (hx : IsOpen X) (hy : IsOpen Y)
    (hd : Disjoint X Y) :
    let F := rotation θ '' collarInner A u s
    let G := rotation θ '' collarInner B v s
    let P := rotation θ '' collarOuter A u s
    let Q := rotation θ '' collarOuter B v s
    Sweep.Window F → Sweep.Window G → Sweep.Window P → Sweep.Window Q →
    IsOpen P → IsOpen Q → closure F ⊆ P → closure G ⊆ Q → closure P ⊆ X → closure Q ⊆ Y →
    WindowComparison ν t ω F G P Q θ := by
  intro F G P Q hF hG hP hQ hpo hqo hFP hGQ hPX hQY k hk hθ δ hδ
  obtain ⟨w,hw,hwθ,heq⟩ := extend_pose hω k hθ
  have hb : Tendsto (fun n => (a n).val * Real.exp (t n)) atTop (𝓝 1) :=
    (tendsto_const_nhds (x := (1:ℝ))).congr
      (fun n => by rw [ha' n,inv_mul_cancel₀ (Real.exp_ne_zero _)])
  obtain ⟨p,e,he,hp,hp'⟩ := pose_collar ht hw hwθ hb A B u v s
  have hT := buffered_transport r hν hS ha hlim hμ hu hv he hp (collarSites_bracket hp') hreg hlo hhi
  have hT' (i : Fin 6) : Transports ρ ν.toMeasure μ π g (fun n =>
      seen (collarSites (sites t w F) (sites t w G) (sites t w P) (sites t w Q) i n))
      (J μ (collarRegion A B u v i s)) := by
    simp_rw [Entry.seen_eq_information]
    exact hT i
  have hsep : Disjoint (closure (collarOuter A u s)) (closure (collarOuter B v s)) := by
    refine Set.disjoint_left.mpr fun x h₁ h₂ => ?_
    have h₁' : rotation θ x ∈ closure P := mem_closure_image (rotation θ).continuous.continuousAt h₁
    have h₂' : rotation θ x ∈ closure Q := mem_closure_image (rotation θ).continuous.continuousAt h₂
    exact Set.disjoint_left.mp hd (hPX h₁') (hQY h₂')
  have hJ := Entry.J_union r hν hS ha (collarRing_isOpen A u s) (collarRing_isOpen B v s)
    (collarRing_window A u s).bounded (collarRing_window B v s).bounded
    (hsep.mono (closure_mono Set.sdiff_subset) (closure_mono Set.sdiff_subset))
  obtain ⟨c,l,h⟩ := Entry.compare_windows (J := fun i => J μ (collarRegion A B u v i s)) r hν hS
    ha hlim hμ ht ha' hw hF hG hP hQ hpo hqo hX hY hx hy hFP hGQ hPX hQY hd hT' hJ hδ
  refine ⟨c,l,Eventually.frequently ?_⟩
  filter_upwards [hk.eventually h] with i hi
  change Comparison ν δ c l (sites t ω F (k i)) (sites t ω G (k i))
    (sites t ω P (k i)) (sites t ω Q (k i))
  change Comparison ν δ c l (sites t w F (k i)) (sites t w G (k i))
    (sites t w P (k i)) (sites t w Q (k i)) at hi
  simpa only [sites,Loop.Time.Lower.Contact.test,heq i] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
