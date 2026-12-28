module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Scale
import Mathlib.Tactic.Linarith

/-! The product domination required from a disconnected cut. Only one
of the two records is confined to the indicated box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {V W : Finset Site}
    {r p : ℕ} {C h N θ b : ℝ} {d : Rate} {c : Site}

/-- Uniform over shapes of both records and translations of the small side. -/
def Cover (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) (p : ℕ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (c : Site) (V W : Finset Site) (h : ℝ),
    0 < h → h ≤ 1 → W ⊆ move c (box (4*r)) →
    (∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) →
    Nonempty (Split ν V W (C * (1/h)^p))

/-- The finite law is only tested on records in its resampled interior. -/
def FiniteCover (C : ℝ) (p : ℕ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (c : Site) (V W Λ : Finset Site) (σ : SpinConfiguration 2)
    (h : ℝ), 0 < h → h ≤ 1 → W ⊆ move c (box (4*r)) →
    (∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) → neighborhood (V ∪ W) ⊆ Λ →
    Nonempty (Split (volumeLaw betaChi Λ 0 σ) V W (C * (1/h)^p))


def Split.raise {B : ℝ} (s : Split ν V W b) (hb : b ≤ B) : Split ν V W B where
  first := s.first
  second := s.second
  upper σ := (s.upper σ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (s.first.pos _).le) (s.second.pos _).le)

theorem power_cost (hd : C ≤ d.C) (hn : 1 ≤ N) (hh : 0 < h)
    (hs : 1 / h ≤ N ^ θ) (ht : θ * p ≤ d.α) :
    C * (1 / h) ^ p ≤ d.C * N ^ d.α := by
  have hp : 0 ≤ N := zero_le_one.trans hn
  have hq : (1 / h) ^ p ≤ N ^ d.α := by
    apply (pow_le_pow_left₀ (by positivity) hs p).trans
    rw [← Real.rpow_mul_natCast hp]
    exact Real.rpow_le_rpow_of_exponent_le hn ht
  exact mul_le_mul hd hq (by positivity) (zero_le_one.trans d.constant)

theorem Cover.at_scale (hc : Cover ν C p) (hd : C ≤ d.C)
    (hr : 0 < r) (hn : 1 ≤ N) (hh : 0 < h) (hu : h ≤ 1)
    (hs : 1 / h ≤ N ^ θ) (ht : θ * p ≤ d.α)
    (hw : W ⊆ move c (box (4*r))) (hv : ∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) :
    Nonempty (Split ν V W (d.C * N ^ d.α)) := by
  obtain ⟨s⟩ := hc r hr c V W h hh hu hw hv
  exact ⟨s.raise (power_cost hd hn hh hs ht)⟩


theorem FiniteCover.at_scale (hc : FiniteCover C p) (hd : C ≤ d.C)
    (hr : 0 < r) (hn : 1 ≤ N) (hh : 0 < h) (hu : h ≤ 1)
    (hs : 1 / h ≤ N ^ θ) (ht : θ * p ≤ d.α)
    (hw : W ⊆ move c (box (4*r))) (hv : ∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖)
    {Λ : Finset Site} (σ : SpinConfiguration 2) (hi : neighborhood (V ∪ W) ⊆ Λ) :
    Nonempty (Split (volumeLaw betaChi Λ 0 σ) V W (d.C * N ^ d.α)) := by
  obtain ⟨s⟩ := hc r hr c V W Λ σ h hh hu hw hv hi
  exact ⟨s.raise (power_cost hd hn hh hs ht)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
end
