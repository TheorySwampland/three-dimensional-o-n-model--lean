module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Definition

/-! Normalize the zero mode of an aligned window by its maximum
over exterior configurations. This normalization is independent
of the reference marginal and makes the deficit contract under
an update of a larger region, even away from the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Trial.Relay.Angle
local notation "Ω" => SpinConfiguration 2

def score (β : ℝ) (D C : Finset Site) (σ : Ω) : ℝ :=
  ∫ z : Circle, windowDensity 2 C (β,updateLaw β D (turn z σ)) (aligned C) ∂XY.uniform

theorem score_eq (β : ℝ) (μ : ProbabilityMeasure Ω) (D C : Finset Site) (σ : Ω) :
    score β D C σ = ground β μ D C σ (aligned C) * windowDensity 2 C (β,μ) (aligned C) := by
  rw [ground_eq]
  simp only [channel, ratio, integral_div]
  exact (div_mul_cancel₀ _ (windowDensity_pos _ _ _).ne').symm

theorem continuous_score (β : ℝ) (D C : Finset Site) : Continuous (score β D C) := by
  let μ := XY.freeState β
  have h : Continuous fun σ => ground β μ D C σ (aligned C) :=
    continuous_curry (aligned C) ((joint_ground β μ D C).comp continuous_swap)
  have he : score β D C = fun σ => ground β μ D C σ (aligned C) *
      windowDensity 2 C (β,μ) (aligned C) := funext (score_eq β μ D C)
  rw [he]
  exact h.mul continuous_const

theorem score_pos (β : ℝ) (D C : Finset Site) (σ : Ω) : 0 < score β D C σ := by
  rw [score_eq β (XY.freeState β)]
  exact mul_pos (ground_pos _ _ _ _ _ _) (windowDensity_pos _ _ _)

theorem exists_max (β : ℝ) (D C : Finset Site) :
    ∃ τ : Ω, ∀ σ, score β D C σ ≤ score β D C τ := by
  obtain ⟨τ,_,hτ⟩ := isCompact_univ.exists_isMaxOn ⟨XY.aligned,Set.mem_univ _⟩
    (continuous_score β D C).continuousOn
  exact ⟨τ,fun _ => hτ (Set.mem_univ _)⟩

def top (β : ℝ) (D C : Finset Site) :=
  score β D C (exists_max β D C).choose

theorem le_top (β : ℝ) (D C : Finset Site) (σ : Ω) : score β D C σ ≤ top β D C :=
  (exists_max β D C).choose_spec σ

theorem top_pos (β : ℝ) (D C : Finset Site) : 0 < top β D C :=
  score_pos _ _ _ _

def loss (β : ℝ) (D C : Finset Site) (σ : Ω) : ℝ := 1 - score β D C σ / top β D C

theorem continuous_loss (β : ℝ) (D C : Finset Site) : Continuous (loss β D C) :=
  continuous_const.sub ((continuous_score β D C).div_const _)

theorem loss_bound (β : ℝ) (D C : Finset Site) (σ : Ω) :
    loss β D C σ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ((div_le_one (top_pos _ _ _)).mpr (le_top _ _ _ _)),
    sub_le_self _ (div_pos (score_pos _ _ _ _) (top_pos _ _ _)).le⟩

theorem boundary (β : ℝ) {D C : Finset Site} (h : C ⊆ D) :
    DependsOn (loss β D C) (↑(neighborhood D \ D) : Set Site) := by
  intro σ τ he
  unfold loss
  rw [score_eq β (XY.freeState β) _ _ σ,score_eq β (XY.freeState β) _ _ τ,
    Collar.ground_on_boundary _ _ h he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit
end
