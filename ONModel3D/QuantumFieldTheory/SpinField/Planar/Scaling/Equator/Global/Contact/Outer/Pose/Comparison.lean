module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Subsequence

/-! A single realization suffices for all poses and all subsequences. -/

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
theorem comparison
    (hu : 0 < u) (hv : 0 < v)
    (hreg : ∀ i, s ∉ exceptional μ (collarRegion A B u v i))
    (hlo : ∀ D, IsOpen D → InnerReach r D)
    (hhi : ∀ i w, s < w → OuterLimit r (collarRegion A B u v i w))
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
  obtain ⟨c,e,h⟩ := compare_collar r hν hS ha hlim hμ ht ha' hw hwθ hu hv hreg hlo hhi
    hX hY hx hy hd hδ hF hG hP hQ hpo hqo hFP hGQ hPX hQY
  refine ⟨c,e,Eventually.frequently ?_⟩
  filter_upwards [hk.eventually h] with i hi
  change Comparison ν δ c e (sites t ω F (k i)) (sites t ω G (k i))
    (sites t ω P (k i)) (sites t ω Q (k i))
  simpa only [sites,Loop.Time.Lower.Contact.test,heq i] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
