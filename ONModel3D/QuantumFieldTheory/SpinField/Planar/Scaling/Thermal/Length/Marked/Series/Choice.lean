module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Drop

/-! Once small-scale histories transfer to the second harmonic,
the width of the suffix can be chosen after specifying arbitrary
separation-dependent margins and an arbitrary strict ratio loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Fusion (B)

structure Chosen (β : Band) (α ρ F ξ : ℝ) (i j : ℕ) : Prop where
  separated : i + 10 ≤ j
  inner : root β α i
  outer : root β α j
  small : Charge.Regular (B (XY.freeState β)) (-ρ) F (2^i)
  large : Charge.Regular (B (XY.freeState β)) (-ρ) F (2^j)
  drop : ratio β j < ξ * ratio β i

variable {α ρ F ξ δ A : ℝ} {β : Band} {i j : ℕ}

theorem Chosen.density (h : Chosen β α ρ F ξ i j) (hα : 0 < α) :
    Charge.Regular (X β) (1+α) ((2:ℝ)^(1+α)) (2^i) ∧
      Charge.Regular (X β) (1+α) ((2:ℝ)^(1+α)) (2^j) :=
  ⟨base (by positivity) h.inner,base (by positivity) h.outer⟩

theorem Chosen.peaks (h : Chosen β α ρ F ξ i j) (hα : 0 < α) :
    Weak.Peak β i ∧ Weak.Peak β j :=
  ⟨peak hα.le h.inner, peak hα.le h.outer⟩

def cost (α F ξ : ℝ) := max (max ((2:ℝ)^(1+α)) F) ξ⁻¹

theorem one_le_cost (α ξ : ℝ) (hF : 1 ≤ F) : 1 ≤ cost α F ξ :=
  hF.trans ((le_max_right ..).trans (le_max_left ..))

theorem fails (hα : 0 < α) (hξ : 0 < ξ) (hq : qualifies α ρ F) :
    ∀ᶠ i : ℕ in atTop, ∀ j, i+10 ≤ j → ∀ β : Band,
      root β α i → root β α j → ¬ Wide α ρ (cost α F ξ) β i j →
      Chosen β α ρ F ξ i j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hq
  filter_upwards [eventually_ge_atTop N] with i hi j hij β h₁ h₂ hw
  have hu := hN i hi β h₁
  have hv := hN j (by omega) β h₂
  exact ⟨hij,h₁,h₂,hu,hv,drop hα hξ ((le_max_left ..).trans (le_max_left ..))
    ((le_max_right ..).trans (le_max_left ..)) (le_max_right ..) hij h₁ h₂ hu hv hw⟩

theorem choose (ht : Current.BoundedTwist) (hα : 0 < α) (hδ : α < δ)
    (hA : 0 < A) (hξ : 0 < ξ) (hq : qualifies α ρ F) (hr : Reflected α ρ (cost α F ξ))
    (D : ℝ) (L : ℕ → ℕ) :
    ∃ N : ℕ, ∀ (β : Band) (n : ℕ), N ≤ n → (2:ℝ)^n * m β ≤ D →
      Charge.Regular (X β) (1+δ) A (2^n) →
      ∃ i j, margin L N n i j ∧ Chosen β α ρ F ξ i j := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (fails hα hξ hq)
  obtain ⟨N,hN⟩ := find_of_reflected ht hα hδ hA hr D (fun k => max J (L k))
  refine ⟨N, fun β n hn hm hg => ?_⟩
  obtain ⟨i,j,⟨hn',hij,ha,hb⟩,hi,hj,hw⟩ := hN β n hn hm hg
  exact ⟨i,j,⟨hn',hij,(le_max_right ..).trans ha,
    (Nat.add_le_add_left (le_max_right ..) j).trans hb⟩,
    hJ i ((le_max_left ..).trans ha) j hij β hi hj hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series
