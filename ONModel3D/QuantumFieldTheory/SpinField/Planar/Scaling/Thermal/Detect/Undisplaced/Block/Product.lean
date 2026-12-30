module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Mark

/-! Independent marks in separated blocks, with one price for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block
open Stress.Fixed.Construction.Mesh.Root.Block

open WallGate NonGaussian Filter

variable (β) in
/-- Translate the free reference cube together with its support. -/
def law (z : Site) (r : ℕ) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw β (move z (box (4 * r))) 0 (exterior 0)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : Site} {L : ℕ} {S : Finset Site}

private theorem core (hν : Row β ν) {C : ℝ}
    (hC : 0 < C) (hcost : ∀ r : ℕ, 2 ≤ r →
      Cost β (box (4*r)) (box r) (cubeWall (4*r)) C)
    (L : ℕ) (c : Site) (S : Finset Site)
    (hS : (S : Set Site).Pairwise (fun i j => 64 < ‖i - j‖))
    (f : Site → Observable) (hf : ∀ v ∈ S, IsBoundedObservable (f v))
    (hd : ∀ v ∈ S, DependsOn (f v) (move (center c L v) (box (5 * width L)) : Set Site)) :
    (∫ σ, ∏ i : ↥S, |f i σ| ∂ν.toMeasure) ≤
      (∏ _i : ↥S, C) * ∏ i : ↥S, ∫ σ, |f i σ| ∂(law β (center c L i) (5 * width L)).toMeasure := by
  let r := 5 * width L
  have hr : 2 ≤ r := by have := width_pos L; unfold r; omega
  have hv := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν.free
  exact limit_estimate (K := ↥S) (Ω := box)
    (D := fun _ (i : ↥S) => move (center c L i) (box (4 * r)))
    (S := fun _ (i : ↥S) => move (center c L i) (box r))
    (T := fun _ (i : ↥S) => move (center c L i) (cubeWall (4 * r)))
    (ν := ν) hν.pos.le
    (fun m => ⟨0,origin_mem m⟩) (C := fun _ : ↥S => C) (fun _ => hC) hv
    (A := fun i : ↥S => (move (center c L i) (box r) : Set Site))
    (μ := fun i : ↥S => law β (center c L i) r)
    (fun _ => tendsto_const_nhds) (family c L hS)
    (Eventually.of_forall fun _ _ => Set.inter_subset_left)
    (Eventually.of_forall fun _ i => (hcost r hr).move_by (center c L i))
    (F := fun i : ↥S => f i) (fun i => hf _ i.property) (fun i => hd _ i.property)

theorem comparison (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ (L : ℕ) (c : Site) (S : Finset Site),
      (S : Set Site).Pairwise (fun i j => 64 < ‖i - j‖) →
      ∀ f : Site → Observable, (∀ v ∈ S, IsBoundedObservable (f v)) →
      (∀ v ∈ S, DependsOn (f v) (move (center c L v) (box (5 * width L)) : Set Site)) →
      (∫ σ, ∏ v ∈ S, |f v σ| ∂ν.toMeasure) ≤
        ∏ v ∈ S, C * ∫ σ, |f v σ| ∂(law β (center c L v) (5 * width L)).toMeasure := by
  obtain ⟨C,hC,hcost⟩ := WallGate.heatedPinning ht
  refine ⟨C,hC,?_⟩
  intro β ν hν L c S hS f hf hd
  have hb := core hν hC (fun r hr => (hcost β hν.pos.le hν.le r (by omega)).1) L c S hS f hf hd
  rw [← Finset.prod_mul_distrib] at hb
  simp only [← Finset.prod_coe_sort S]
  exact hb

end Block

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block
open Stress.Fixed.Construction.Mesh.Root.Block

open ProbabilityTheory NonGaussian

variable {Ω : Type} [MeasurableSpace Ω]

variable (β) in
structure Marks (π : Measure Ω) (c : Site) (L : ℕ) (S : Finset Site)
    (F : Site → Ω → Observable) (ξ : ℝ) : Prop where
  measurable : ∀ v ∈ S, Measurable (Function.uncurry (F v))
  range : ∀ v ∈ S, ∀ η σ, F v η σ ∈ Set.Icc (0 : ℝ) 1
  support : ∀ v ∈ S, ∀ η, DependsOn (F v η)
    (move (center c L v) (box (5 * width L)) : Set Site)
  independent : ∀ σ, iIndepFun (fun i : ↥S => fun η => F i η σ) π
  small : ∀ v ∈ S, (∫ σ, ∫ η, F v η σ ∂π
    ∂(law β (center c L v) (5 * width L)).toMeasure) ≤ ξ

variable {π : Measure Ω} {c : Site} {L : ℕ}
    {S : Finset Site} {F : Site → Ω → Observable} {ξ : ℝ}

theorem Marks.nonneg (h : Marks β π c L S F ξ) {v : Site} (hv : v ∈ S)
    (σ : SpinConfiguration 2) : 0 ≤ Block.average π F v σ :=
  integral_nonneg fun η => (h.range v hv η σ).1

theorem Marks.factor (h : Marks β π c L S F ξ) (σ : SpinConfiguration 2) :
    (∫ η, ∏ v ∈ S, F v η σ ∂π) = ∏ v ∈ S, |Block.average π F v σ| := by
  have hm (i : ↥S) : Measurable (fun η => F i η σ) :=
    (h.measurable i i.property).comp measurable_prodMk_right
  have he : (∏ v ∈ S, |Block.average π F v σ|) = ∏ v ∈ S, Block.average π F v σ :=
    Finset.prod_congr rfl fun _ hv => abs_of_nonneg (h.nonneg hv σ)
  rw [he]
  simp only [← Finset.prod_coe_sort S]
  exact (h.independent σ).integral_fun_prod_eq_prod_integral fun i =>
    (hm i).aestronglyMeasurable

theorem Marks.bounded [IsProbabilityMeasure π] (h : Marks β π c L S F ξ) {v : Site}
    (hv : v ∈ S) : IsBoundedObservable (Block.average π F v) := by
  refine ⟨((h.measurable v hv).stronglyMeasurable.integral_prod_left'
    (μ := π)).measurable,1,?_⟩
  intro σ
  have hb : ∀ᵐ η ∂π, ‖F v η σ‖ ≤ 1 := by
    filter_upwards with η
    rw [Real.norm_eq_abs,abs_of_nonneg (h.range v hv η σ).1]
    exact (h.range v hv η σ).2
  simpa only [Block.average,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const hb

theorem Marks.localize (h : Marks β π c L S F ξ) {v : Site} (hv : v ∈ S) :
    DependsOn (Block.average π F v) (move (center c L v) (box (5 * width L)) : Set Site) :=
  fun _ _ he => integral_congr_ae (.of_forall fun η => h.support v hv η he)

theorem marked_all (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν → ∀ {Ω : Type} [MeasurableSpace Ω] (π : Measure Ω)
      [IsProbabilityMeasure π] (L : ℕ) (c : Site) (S : Finset Site),
      (S : Set Site).Pairwise (fun i j => 64 < ‖i - j‖) →
      ∀ (F : Site → Ω → Observable) (ξ : ℝ), Marks β π c L S F ξ →
      (∫ σ, ∫ η, ∏ v ∈ S, F v η σ ∂π ∂ν.toMeasure) ≤ (C * ξ) ^ S.card := by
  obtain ⟨C,hC,h⟩ := comparison ht
  refine ⟨C,hC,?_⟩
  intro β ν hν Ω mΩ π hπ L c S hS F ξ hF
  simp_rw [hF.factor]
  refine (h β ν hν L c S hS (Block.average π F) (fun _ hv => hF.bounded hv)
    (fun _ hv => hF.localize hv)).trans ?_
  refine le_trans ?_ (Finset.prod_const (s := S) (C * ξ)).le
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC.le
    (integral_nonneg fun _ => abs_nonneg _)) ?_
  intro v hv
  apply mul_le_mul_of_nonneg_left _ hC.le
  simp_rw [abs_of_nonneg (hF.nonneg hv _)]
  exact hF.small v hv

end Block

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end
