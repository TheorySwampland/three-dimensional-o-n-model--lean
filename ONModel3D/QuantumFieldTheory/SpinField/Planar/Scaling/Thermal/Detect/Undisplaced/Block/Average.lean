module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.World

/-! The average influence of a far region through a field of blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open StatisticalMechanics.FixedCenter.Five
open Probe

variable {ν : Grid.Law} {I : Type} [Fintype I] {A B : Finset Site}
    {c : Site} {L n : ℕ} {S : I × Fin 2 → Observable} {hS : ∀ u, Measurable (S u)}
    {y : I × Fin 2 → ℝ} {W : Observable} {D : ℝ}

theorem gap_fixed (hν : IsGibbsState β ν)
    (hA : A ⊆ region c L (core n)) (hB : Disjoint B (region c L (interior n)))
    (hl : ∀ u, Block.Local L (S u))
    (a : Score (spins c L) (interior n) (conditional β c L S hS y))
    (hW : Gap.Report.Test W D) (hp : ∀ σ, 0 ≤ W σ)
    (hc : Covers (world c L S hS y hl a) (Block.shell n) n W) :
    let μ := Heat.post ν.toMeasure (table S) 1 y
    Height.Endpoint.gap μ A B ≤
      2 * Real.exp (-(Probe.decay * n)) *
        ((Block.shell n).card * Real.exp charge + 2 * ∫ σ, W σ ∂μ) := by
  let μ := Heat.post ν.toMeasure (table S) 1 y
  have : IsProbabilityMeasure μ :=
    Heat.probability_post _ (measurable_table hS) one_pos y
  let Λ := region c L (interior n)
  refine Height.Endpoint.gap_le_of_update (μ := μ) (K := Posterior.conditioned β S hS y Λ)
    (fun h => Posterior.conditioned.gibbs S hS y hν Λ h) ?_ hW ?_
  · intro σ
    filter_upwards [Posterior.conditioned.fixed S hS y Λ σ] with τ ht x hx
    exact ht x (Finset.disjoint_left.mp hB hx)
  · intro σ τ f hf hd
    exact (guard n).compare (world c L S hS y hl a) hW hp hc σ τ hf
      (uses_iff.mpr (hd.mono (Finset.coe_subset.mpr hA)))

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : Grid.Law} {S : Ω → I × Fin 2 → Observable} {ε C : ℝ}
    {c : Site} {L n : ℕ} {A B : Finset Site}

theorem report_estimate (hν : IsGibbsState β ν)
    (π : Measure Ω) [IsProbabilityMeasure π] (hc : Probe.Exceptions ε C)
    (hA : A ⊆ region c L (core n)) (hB : Disjoint B (region c L (interior n)))
    (hS : ∀ i, Measurable fun p : Ω × SpinConfiguration 2 => S p.1 i p.2)
    (hs : ∀ η i, Measurable (S η i)) (hl : ∀ η u, Block.Local L (S η u))
    (a : ∀ η y, Probe.Score (spins c L) (interior n) (conditional β c L (S η) (hs η) y))
    (bad : Finset Site)
    (hm : ∀ v, Measurable fun p : Draw Ω I => (a p.2.1 p.2.2).score v p.1)
    (hz : ∀ v ∉ interior n, ∀ η y σ, (a η y).score v σ = 0)
    (ht : ∀ D : Finset Site, D ⊆ interior n →
      (D : Set Site).Pairwise (fun i j => 64 < ‖i-j‖) → Disjoint D bad →
      (∫ p, ∏ v ∈ D, (a p.2.1 (output (S p.2.1) (p.1,p.2.2))).score v p.1
        ∂ν.toMeasure.prod (π.prod (Grid.noise I))) ≤ ε ^ D.card) :
    (∫ η, Height.Endpoint.tv ν (S η) A B ∂π) ≤ averagePrice C bad.card n := by
  let μ := ν.toMeasure.prod (π.prod (Grid.noise I))
  let R := μ.map (reported S)
  have hq := measurable_reported hS
  have : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  let r := fun v (p : Draw Ω I) => (a p.2.1 p.2.2).score v p.1
  have hr (v p) : r v p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(a p.2.1 p.2.2).positive v p.1,(le_abs_self _).trans
      (((a p.2.1 p.2.2).managed v).2 p.1)⟩
  have hsparse (D : Finset Site) (hD : (D : Set Site).Pairwise (fun i j => 64 < ‖i-j‖))
      (hd : Disjoint D bad) : (∫ p, ∏ v ∈ D, r v p ∂R) ≤ ε ^ D.card := by
    by_cases hu : D ⊆ interior n
    · have hf : Measurable fun p => ∏ v ∈ D, r v p :=
        Finset.measurable_fun_prod _ fun v _ => hm v
      rw [show R = μ.map (reported S) from rfl,
        integral_map_of_stronglyMeasurable hq hf.stronglyMeasurable]
      exact ht D hu hD hd
    · obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hu
      have he (p) : (∏ u ∈ D, r u p) = 0 :=
        Finset.prod_eq_zero hv (hz v hv' _ _ _)
      simp only [he,integral_zero]
      exact pow_nonneg hc.small.le _
  obtain ⟨W,hW⟩ := hc.covers R r bad hm hr hsparse (Block.shell n) n
  obtain ⟨d,hwd⟩ := hW.bounded
  have hp (η : Ω) (y : I × Fin 2 → ℝ) :
      Gap.Report.Test (fun σ => W (σ,η,y)) d :=
    hwd.comp (measurable_id.prodMk (measurable_const (a := (η,y))))
  have hv := Height.Variation.tv_average ν π hS hwd (A := A) (B := B)
    (a := 2 * Real.exp (-(Probe.decay * n)))
    (b := (Block.shell n).card * Real.exp Probe.charge)
    (fun η y => gap_fixed hν hA hB (hl η) (a η y) (hp η y)
      (fun σ => hW.nonneg (σ,η,y))
      (fun o ho D h₁ h₂ σ => hW.pays o ho D h₁ h₂ (σ,η,y)))
  have he := hW.mean
  rw [show R = μ.map (reported S) from rfl,
    integral_map_of_stronglyMeasurable hq hwd.1.stronglyMeasurable] at he
  exact hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he zero_le_two))
    (mul_nonneg zero_le_two (Real.exp_pos _).le))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
