module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.World
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Mark

/-! The posterior of a table as a field of blocks. -/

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

variable (c : Site) (L : ℕ) {I : Type} [Fintype I] (S : I × Fin 2 → Observable)
    (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)

variable (β) in
def conditional (V : Finset Site) (σ : SpinConfiguration 2) :
    ProbabilityMeasure (SpinConfiguration 2) :=
  Posterior.conditioned β S hS y (region c L V) σ

def world (hlocal : ∀ u, Block.Local L (S u)) {V₀ : Finset Site}
    (s : Probe.Score (spins c L) V₀ (conditional β c L S hS y)) :
    Probe.World (SpinConfiguration 2) V₀ where
  toBlocks := spins c L
  law := conditional β c L S hS y
  stay V σ := (Posterior.conditioned.fixed S hS y (region c L V) σ).mono
    (fun _ h => fixed_iff.mpr h)
  congr h := Posterior.conditioned_congr S hS y (fixed_iff.mp h)
  test := by
    intro V f A h
    exact Posterior.conditioned.test S hS y (region c L V) h
  tower := by
    intro U V hu σ f A h
    exact Posterior.conditioned.tower S hS y (region_mono hu) σ h
  boundary := by
    intro V σ τ h f A hf hd
    exact Posterior.conditioned_local S hS y (boundary c L V) (agree_boundary c L h)
      (fun u => (hlocal u).dichotomy c V) hf (uses_iff.mp hd)
  score := s.score
  managed := s.managed
  positive := s.positive
  known := s.known
  probe := s.probe

end Block

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

variable {c v : Site} {L : ℕ} {I K : Type} [Fintype I] [Fintype K]
    {S : I × Fin 2 → Observable} {hS : ∀ i, Measurable (S i)} {y : I × Fin 2 → ℝ}
    {T : K × Fin 2 → Observable} {hT : ∀ i, Measurable (T i)} {z : K × Fin 2 → ℝ}
    {V J : Finset Site} {f : Observable} {D : ℝ}

variable (β) in
/-- The retained reports give exactly the same local update. This is
also allowed when the two tables have different index types. -/
def Same (c : Site) (L : ℕ) (S : I × Fin 2 → Observable)
    (hS : ∀ i, Measurable (S i)) (y : I × Fin 2 → ℝ) (v : Site)
    (T : K × Fin 2 → Observable) (hT : ∀ i, Measurable (T i)) (z : K × Fin 2 → ℝ) : Prop :=
  ∀ J ∈ pinsets v, pinned β c L S hS y v J = pinned β c L T hT z v J

theorem tile_compare (hf : Gap.Report.Test f D) (hd : DependsOn f (tile c L v : Set Site))
    (T : K × Fin 2 → Observable) (hT : ∀ i, Measurable (T i))
    (z : K × Fin 2 → ℝ) (J : Finset Site) (σ : SpinConfiguration 2) :
    |(∫ τ, f τ ∂(pinned β c L T hT z v J σ).toMeasure) -
      (∫ τ, f τ ∂(reference β c L T hT z v J σ).toMeasure)| ≤
        D * localGap β c L T hT z v J σ := by
  let B := tile c L v
  let g : Pattern 2 B → ℝ := f ∘ fillRegion B (exterior 0)
  have hg : Gap.Report.Test g D := hf.comp (continuous_fill B (exterior 0)).measurable
  have he (μ : Grid.Law) :
      (∫ τ, f τ ∂μ.toMeasure) = ∫ b, g b ∂μ.toMeasure.map (LayerBridge.Exterior.read B) := by
    rw [integral_map_of_stronglyMeasurable (LayerBridge.Exterior.continuous_read B).measurable hg.1.stronglyMeasurable]
    exact integral_congr_ae (.of_forall fun τ => hd fun i hi => by
      change τ i = fillRegion B (exterior 0) (LayerBridge.Exterior.read B τ) i
      rw [fillRegion,dite_eq_left (show i ∈ B from hi)]
      rfl)
  rw [he,he]
  exact hg.variation

theorem Same.compare (h : Same β c L S hS y v T hT z) (hv : v ∈ V)
    (hf : Gap.Report.Test f D) (hd : DependsOn f (tile c L v : Set Site))
    (σ : SpinConfiguration 2) :
    |(∫ τ, f τ ∂(conditional β c L S hS y V σ).toMeasure) -
      (∫ τ, f τ ∂(reference β c L T hT z v (hidden v V) σ).toMeasure)| ≤
      D * (2 * ∫ τ, mark β c L T hT z v τ ∂(conditional β c L S hS y V σ).toMeasure) := by
  let J := hidden v V
  let U := move v (box 3) ∩ V
  let μ := conditional β c L S hS y V σ
  let a := ∫ τ, f τ ∂(reference β c L T hT z v J σ).toMeasure
  let F := fun τ => ∫ ω, f ω ∂(conditional β c L S hS y U τ).toMeasure
  have hJ := hidden_mem hv
  have hF : Gap.Report.Test F D := Posterior.conditioned.test S hS y (region c L U) hf
  have ht : (∫ τ, F τ ∂μ.toMeasure) = ∫ τ, f τ ∂μ.toMeasure :=
    Posterior.conditioned.tower S hS y (region_mono Finset.inter_subset_right) σ hf
  have hm := (mark_test (β := β) c L T hT z v).integrable μ.toMeasure
  have hD : 0 ≤ D := (abs_nonneg _).trans (hf.2 σ)
  have he : ∀ᵐ τ ∂μ.toMeasure, |F τ - a| ≤ D * (2 * mark β c L T hT z v τ) := by
    filter_upwards [Posterior.conditioned.fixed S hS y (region c L V) σ] with τ hτ
    have href : reference β c L T hT z v J τ = reference β c L T hT z v J σ :=
      reference_depends T hT z c L v J (fun i hi => hτ i fun hh =>
        (Finset.mem_sdiff.mp (mem_region.mp hi)).2 (mem_region.mp hh))
    have hp : pinned β c L T hT z v J τ = conditional β c L S hS y U τ := by
      rw [← h J hJ,pinned,free_hidden]
      rfl
    have hb := tile_compare (β := β) hf hd T hT z J τ
    rw [href,hp] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (mark_ge c L T hT z v hJ τ) hD)
  have h₁ := integral_mono_ae (((hF.integrable μ.toMeasure).sub (integrable_const a)).abs)
    ((hm.const_mul 2).const_mul D) he
  have h₂ : |∫ τ, F τ - a ∂μ.toMeasure| ≤
      ∫ τ, D * (2 * mark β c L T hT z v τ) ∂μ.toMeasure :=
    abs_integral_le_integral_abs.trans h₁
  rw [integral_sub (hF.integrable _) (integrable_const _),ht,integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_const_mul] at h₂
  exact h₂

theorem Same.probe (h : Same β c L S hS y v T hT z) (hv : v ∈ V)
    {σ τ : SpinConfiguration 2}
    (he : ∀ u ∉ V, ‖u-v‖ ≤ 3 → (spins c L).agree u σ τ)
    (hf : Gap.Report.Test f D) (hd : DependsOn f (tile c L v : Set Site)) :
    (∫ x, f x ∂(conditional β c L S hS y V σ).toMeasure) -
      (∫ x, f x ∂(conditional β c L S hS y V τ).toMeasure) ≤
      D * (2 * ((∫ x, mark β c L T hT z v x ∂(conditional β c L S hS y V σ).toMeasure) +
        ∫ x, mark β c L T hT z v x ∂(conditional β c L S hS y V τ).toMeasure)) := by
  have h₁ := (le_abs_self _).trans (h.compare hv hf hd σ)
  have h₂ := (neg_le_abs _).trans (h.compare hv hf hd τ)
  rw [reference_depends T hT z c L v (hidden v V) (hidden_agree he)] at h₁
  linarith

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
