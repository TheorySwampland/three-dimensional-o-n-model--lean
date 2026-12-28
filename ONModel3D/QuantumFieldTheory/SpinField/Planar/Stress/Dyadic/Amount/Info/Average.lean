module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Except
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Average

/-!
# Averaging the block comparison in the joint experiment

The sample space carries the spins, the public layer, and the stored
reports. After applying the reserve at fixed reports, the posterior
average is returned to the original experiment once.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : Grid.Law} {S : Ω → I × Fin 2 → Observable} {ε C : ℝ}
    {c : Site} {L n : ℕ} {A B : Finset Site}

abbrev Draw (Ω I : Type) := SpinConfiguration 2 × Ω × (I × Fin 2 → ℝ)

def reported (S : Ω → I × Fin 2 → Observable) (p : Draw Ω I) : Draw Ω I :=
  (p.1,p.2.1,output (S p.2.1) (p.1,p.2.2))

omit [Fintype I] in
theorem measurable_reported
    (hS : ∀ i, Measurable fun p : Ω × SpinConfiguration 2 => S p.1 i p.2) :
    Measurable (reported S) := by
  refine measurable_fst.prodMk (measurable_snd.fst.prodMk (Measurable.of_eval fun i => ?_))
  exact ((hS i).comp (measurable_snd.fst.prodMk measurable_fst)).add
    ((measurable_pi_apply i).comp measurable_snd.snd)

def averagePrice (C : ℝ) (b n : ℕ) : ℝ :=
  2 * Real.exp (-(Probe.decay * n)) *
    ((shell n).card * Real.exp Probe.charge +
      2 * ((shell n).card * (Real.exp (2 * b) * C * Real.exp (Probe.decay / 2 * n))))

theorem report_estimate (hν : IsGibbsState betaChi ν)
    (π : Measure Ω) [IsProbabilityMeasure π] (hc : Probe.Exceptions ε C)
    (hA : A ⊆ region c L (core n)) (hB : Disjoint B (region c L (interior n)))
    (hS : ∀ i, Measurable fun p : Ω × SpinConfiguration 2 => S p.1 i p.2)
    (hs : ∀ η i, Measurable (S η i)) (hl : ∀ η u, Local L (S η u))
    (a : ∀ η y, Probe.Score (spins c L) (interior n) (conditional c L (S η) (hs η) y))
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
  obtain ⟨W,hW⟩ := hc.covers R r bad hm hr hsparse (shell n) n
  obtain ⟨d,hwd⟩ := hW.bounded
  have hp (η : Ω) (y : I × Fin 2 → ℝ) :
      Test (fun σ => W (σ,η,y)) d :=
    hwd.comp (measurable_id.prodMk (measurable_const (a := (η,y))))
  have hv := Height.Variation.tv_average ν π hS hwd (A := A) (B := B)
    (a := 2 * Real.exp (-(Probe.decay * n)))
    (b := (shell n).card * Real.exp Probe.charge)
    (fun η y => gap_fixed hν hA hB (hl η) (a η y) (hp η y)
      (fun σ => hW.nonneg (σ,η,y))
      (fun o ho D h₁ h₂ σ => hW.pays o ho D h₁ h₂ (σ,η,y)))
  have he := hW.mean
  rw [show R = μ.map (reported S) from rfl,
    integral_map_of_stronglyMeasurable hq hwd.1.stronglyMeasurable] at he
  exact hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he zero_le_two))
    (mul_nonneg zero_le_two (Real.exp_pos _).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
