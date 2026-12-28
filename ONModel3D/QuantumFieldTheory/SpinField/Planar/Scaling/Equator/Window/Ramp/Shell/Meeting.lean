module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite
import Mathlib.Tactic.Linarith

/-! Transferring finite plans between the restricted and complete
observation laws. The selected set has finite range even for a
continuous height parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open scoped ENNReal
open Stress.Fixed.Construction.Displacement.Report


variable {μ : Channel.State} {X : ℝ} {U : Finset Site} {L R E : Finset Label}

theorem cmi_eq (μ : Channel.State) (X : ℝ)
    (hl : sites L ⊆ U) (he : sites E ⊆ U) (hr : sites R ⊆ U) :
    cmi (H μ X U) L E R = cmi (White.H μ X) L E R := by
  have h₁ : sites (L ∪ E) ⊆ U := by rw [sites_union]; exact union_subset hl he
  have h₂ : sites (E ∪ R) ⊆ U := by rw [sites_union]; exact union_subset he hr
  have h₃ : sites (L ∪ E ∪ R) ⊆ U := by rw [sites_union]; exact union_subset h₁ hr
  rw [cmi, cmi, H_of_subset μ X h₁, H_of_subset μ X h₂,
    H_of_subset μ X he, H_of_subset μ X h₃]


theorem plan_integrable {Ω : Type} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω)
    {A : Ω → Finset Site} (ha : ∀ ω, A ω ⊆ U)
    (hm : ∀ f : Finset Site → ℝ≥0∞, Measurable fun ω => f (A ω))
    (k : Finset Site → ℝ) (hk : ∀ ω, 0 ≤ k (A ω)) :
    Integrable (fun ω => k (A ω)) ρ.toMeasure := by
  have hf := (hm (fun S => ENNReal.ofReal (k S))).ennreal_toReal
  have he (ω : Ω) : (ENNReal.ofReal (k (A ω))).toReal = k (A ω) :=
    ENNReal.toReal_ofReal (hk ω)
  simp only [he] at hf
  apply Integrable.of_bound hf.aestronglyMeasurable (∑ S ∈ U.powerset, ‖k S‖)
  exact ae_of_all _ fun ω => single_le_sum (f := fun S => ‖k S‖) (fun _ _ => norm_nonneg _)
    (mem_powerset.mpr (ha ω))

namespace Problem

variable {n B : ℕ} {M δ m : ℝ} (g : Problem n M δ m B)

def Λ := move g.y (box (20 * B))

theorem contains : g.W ⊆ g.Λ :=
  map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega))

theorem room : move g.y (box (4 * g.R)) ⊆ g.Λ :=
  map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ)
    (by have := g.unit_ge; omega))


theorem core : move g.y (box (2 * g.R)) ⊆ g.W :=
  map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ)
    (by have := g.unit_ge; omega))

theorem seen_truth (k : ℕ) (u : Fin n → ℝ) : (g.seen k u).toLeft = g.J := by
  ext z
  simp [seen, Panel.read]

theorem seen_tags (k : ℕ) (u : Fin n → ℝ) :
    (g.seen k u).toRight = Bridge.tags (g.panel k u) := by
  ext z
  rw [seen, ← Bridge.tags_read]
  simp [truth]

theorem limited {k : ℕ} {u : Fin n → ℝ} (hu : u ∈ cube (Fin n))
    (hM : 0 ≤ M) (hm : 0 ≤ m) : Bridge.Limited (g.seen k u).toRight (M * m ^ 3) := by
  classical
  rw [g.seen_tags]
  apply Bridge.tags_limited (U := g.S) (by positivity)
  refine ⟨filter_subset _ _, fun i hi => ?_⟩
  have h := g.motion.bound u hu i (mem_filter.mp hi).1
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left g.upper hM)⟩

theorem panel_local (k : ℕ) (u : Fin n → ℝ) :
    ∀ j ∈ (g.seen k u).toRight, j.1 ∈ g.Λ := by
  intro j hj
  apply g.contains
  exact g.seen_local k u (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hj))


theorem cross_eq (X : ℝ) (i : Fin n) (u : Fin n → ℝ) {L R : Panel} {A : Finset Site}
    (hl : L.support ⊆ g.W) (hr : R.support ⊆ g.W) (ha : A ⊆ g.W) :
    g.cross X i u A L R =
      cmi (White.H g.μ X) L.read (labels (g.J ∪ A) (g.seen (i.val + 1) u).toRight) R.read := by
  let D := g.seen (i.val + 1) u
  have he : sites (D ∪ truth A) ⊆ g.W := by
    rw [sites_union, sites_truth]
    exact union_subset (g.seen_local _ _) ha
  have hh : D ∪ truth A = labels (g.J ∪ A) D.toRight := by
    have hk := labels_eq D
    rw [show D.toLeft = g.J from g.seen_truth _ _, labels] at hk
    rw [labels, truth_union, show truth g.J ∪ truth A ∪ D.toRight.image Sum.inr =
      truth g.J ∪ D.toRight.image Sum.inr ∪ truth A by ac_rfl, hk]
  rw [cross, cmi_eq g.μ X (by rwa [sites_read]) he (by rwa [sites_read]), hh]

end Problem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
