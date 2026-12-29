module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Factor.Footprint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Dense

/-! The physical net and its magnetic multipliers satisfy the comparison properties. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open UniqueCFT.Entropy
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Recover (pullback)
open Planar.Recovery.Plane (Realization space vacuum)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "H" => Hilbert hν v₀ τ

open Planar.Recovery.Plane.Footprint (J)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Planar.Recovery.Plane.Sheet (multiplier multiplier_apply)

local notation "𝐉" => j r hν hS ha hl hn hu v₀ ht he
local notation "𝐃" => net P N 𝐉

include r hν hS ha hl hn hW ht he in
private theorem cover_two {O₁ O₂ E : Set ℂ} (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) (hE : E ⊆ O₁ ∪ O₂) :
    J μ E ≤ J μ O₁ ⊔ J μ O₂ := by
  have hi := Planar.Recovery.Plane.Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ h => Light.Slab.Band.estimate.strip hν hW (ht.mono_left h))
  rcases (O₁ ∪ O₂).eq_empty_or_nonempty with hn' | hne
  · exact (Planar.Recovery.Plane.Footprint.J_mono (hE.trans (hn' ▸ empty_subset _))).trans le_sup_left
  · exact (footprint_le_rectangle_join μ h₁ h₂ hE hne).trans (sup_le_sup
      (rectangleRecord_le_footprint r hν hS ha hl hn hi Subset.rfl h₁)
      (rectangleRecord_le_footprint r hν hS ha hl hn hi Subset.rfl h₂))

include r hν hS ha hl hn hW ht he in
private theorem cover_finite {ι : Type} (s : Finset ι) (O : ι → Set ℂ) (E : Set ℂ) (hs : s.Nonempty)
    (ho : ∀ i ∈ s, IsOpen (O i)) (hE : E ⊆ ⋃ i ∈ s, O i) : J μ E ≤ ⨆ i ∈ s, J μ (O i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing E with
  | singleton i =>
    refine (Planar.Recovery.Plane.Footprint.J_mono (hE.trans ?_)).trans
      (le_iSup₂_of_le i (Finset.mem_singleton_self i) le_rfl)
    simp
  | cons i s hi hs ih =>
    have hU : IsOpen (⋃ k ∈ s, O k) :=
      isOpen_biUnion fun k hk => ho k (Finset.mem_cons_of_mem hk)
    have hE' : E ⊆ O i ∪ ⋃ k ∈ s, O k := by
      intro w hw
      obtain ⟨k,hk,hw⟩ := mem_iUnion₂.mp (hE hw)
      rcases Finset.mem_cons.mp hk with rfl | hk
      · exact Or.inl hw
      · exact Or.inr (mem_iUnion₂.mpr ⟨k,hk,hw⟩)
    refine (cover_two r hν hS ha hl hn hW ht he (ho i (Finset.mem_cons_self i s)) hU hE').trans
      (sup_le (le_iSup₂_of_le i (Finset.mem_cons_self i s) le_rfl) ?_)
    exact (ih _ (fun k hk => ho k (Finset.mem_cons_of_mem hk)) Subset.rfl).trans
      (iSup₂_le fun k hk => le_iSup₂_of_le k (Finset.mem_cons_of_mem hk) le_rfl)

private theorem zero_event {E : Set (Field 2)} {y : space μ}
    (hy : ⇑y.val =ᵐ[μ.toMeasure] E.indicator (fun _ => (1:ℂ))) :
    ∃ E₀, MeasurableSet[zeroRecord] E₀ ∧ E =ᵐ[μ.toMeasure] E₀ := by
  obtain ⟨g,hg,hyg⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp y.property
  refine ⟨g ⁻¹' {1},hg.measurable (measurableSet_singleton 1),?_⟩
  filter_upwards [hy,hyg] with φ h₁ h₂
  change φ ∈ E ↔ g φ = 1
  rw [← h₂,h₁]
  by_cases h : φ ∈ E <;> simp [h]

include hS ha hl hn he

private theorem restrict_physical {E : Set (Field 2)} {X : H →L[ℂ] H} (hX : X ∈ 𝐃)
    (hE : Marks 𝐉 E (X Ω)) : Restricts 𝐉 E X := by
  obtain ⟨y₀,hy₀,hv⟩ := hE
  obtain ⟨E₀,hE₀,hEE⟩ := zero_event hy₀
  let f : Field 2 → ℝ := E₀.indicator fun _ => 1
  have hf : Measurable[zeroRecord] f := measurable_const.indicator hE₀
  have hb (φ : Field 2) : |f φ| ≤ 1 := by
    by_cases h : φ ∈ E₀ <;> simp [f,h]
  let Q := multiplier μ f hf hb
  have hj := j_vacuum r hν hS ha hl hn hu v₀ ht he
  have hi := Planar.Recovery.Plane.Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ h => Light.Slab.Band.estimate.strip hν hW (ht.mono_left h))
  have hclosed : IsClosed {x : space μ | X (𝐉 x) = 𝐉 (Q x)} :=
    isClosed_eq (X.continuous.comp (𝐉).continuous) ((𝐉).continuous.comp Q.continuous)
  have hall (x : space μ) : X (𝐉 x) = 𝐉 (Q x) := by
    refine Planar.Recovery.Plane.Arm.Action.ext_unit (X.comp (𝐉).toContinuousLinearMap)
      ((𝐉).toContinuousLinearMap.comp Q) ?_ x
    intro u hu' hub
    obtain ⟨F,hF,bF,heF⟩ := Planar.Recovery.Plane.Sheet.exists_bounded_representative μ u hu' hub
    change Planar.Recovery.Plane.Embedding.realVector u hu' ∈ {x : space μ | X (𝐉 x) = 𝐉 (Q x)}
    rw [← Planar.Recovery.Plane.Sheet.multiplier_vacuum μ F hF bF u hu' heF]
    refine hclosed.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    obtain ⟨C,g,b,hC,_,hg,bg,hd,hfit,hsq⟩ :=
      Scaling.Recovery.Plane.Arm.Exhaust.approximate r hν hS ha hl hn hu hi he hF bF hε
    obtain ⟨hmem,hact⟩ := Planar.Recovery.Plane.Arm.Diagonal.lift r hν hS ha hl hn hu hW ht he hC hfit hg bg hsq
    refine ⟨multiplier μ g hg bg (vacuum μ),?_,?_⟩
    · have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp
        (Planar.Recovery.Plane.Arm.Diagonal.abelian hX) _ hmem
      have h₁ := DFunLike.congr_fun hcomm Ω
      change (pullback P (Magnetic.op V b)) (X Ω) = X ((pullback P (Magnetic.op V b)) Ω) at h₁
      rw [← hv,← hj,hact,hact] at h₁
      change X (𝐉 _) = 𝐉 _
      rw [← h₁]
      apply congrArg 𝐉
      apply Subtype.ext
      rw [multiplier_apply,multiplier_apply]
      apply Lp.ext
      filter_upwards [Planar.Recovery.Plane.Sheet.mul_ae μ.toMeasure g (hg.mono zeroRecord_le le_rfl) bg y₀.val,
        Planar.Recovery.Plane.Sheet.mul_ae μ.toMeasure f (hf.mono zeroRecord_le le_rfl) hb
          (multiplier μ g hg bg (vacuum μ)).val,
        Planar.Recovery.Plane.Sheet.mul_ae μ.toMeasure g (hg.mono zeroRecord_le le_rfl) bg (vacuum μ).val,
        Planar.Recovery.Plane.vacuum_ae μ,hy₀,hEE.mem_iff] with φ a₁ a₂ a₃ a₄ a₅ a₆
      rw [a₁,a₂,multiplier_apply,a₃,a₄,a₅]
      by_cases h : φ ∈ E₀
      · simp [f,h,a₆.mpr h]
      · simp [f,h,mt a₆.mp h]
    · rw [Planar.Recovery.Plane.Arm.Diagonal.distance]
      exact hd
  intro x
  refine ⟨Q x,hall x,?_⟩
  rw [multiplier_apply]
  filter_upwards [Planar.Recovery.Plane.Sheet.mul_ae μ.toMeasure f (hf.mono zeroRecord_le le_rfl) hb x.val,
    hEE.mem_iff] with φ a₁ a₂
  rw [a₁]
  by_cases h : φ ∈ E₀
  · simp [f,h,a₂.mpr h]
  · simp [f,h,mt a₂.mp h]

/-- The magnetic multipliers of the physical net form a sector. -/
theorem sector : Sector Ω N 𝐃 𝐉 where
  ambient := Light.Symmetry.ambient hν hS ha hl hn hu hW ht he
  vacuum := j_vacuum r hν hS ha hl hn hu v₀ ht he
  abelian := Planar.Recovery.Plane.Arm.Diagonal.abelian
  restrict := restrict_physical r hν hS ha hl hn hu hW ht he
  cover := cover_finite r hν hS ha hl hn hW ht he

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
