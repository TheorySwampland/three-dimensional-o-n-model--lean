module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Flux
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Removing the collar preserves the common flux identity. Only its weighted difference is required to vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Read (SlitBound slit_prepared)
open Level.Read.Mix (gain direction norm_direction)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {X : ℕ → H} {P Q R B E L A : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {s t C u : ℝ}

variable [TopologicalSpace.SeparableSpace H]
    {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {N S T V : Set ℂ} {c p : ℂ} {b d r : ℝ}
local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Refined.Dyadic (step)
open Refined.Surface (State)
open Refined.Section (charge)
open Cap.Reservoir (Schedule Sample tail)
open Cap.Window (Atoms ring)
variable {E₀ : Set ℂ} {δ i o : ℝ} {d₀ : ℕ → ℝ}

local notation "E₁" => ball c b
local notation "T₁" => ring c i o
local notation "W₀" => W (envelope u)

open Cap.Window (innerForm outerForm)
open Real

omit [TopologicalSpace.SeparableSpace H] in
theorem fluxes {ρ a b : ℝ} (hr : ρ ∈ Ioo 0 π) (h : balance ρ a b = 0) :
    ∃ d, a = flux ρ (fun _ => d) ∧ b = flux (π-ρ) (fun _ => d) := by
  have hc : cos ρ < 1 := by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hr.2.le hr.1
  have ht := sin_pos_of_pos_of_lt_pi hr.1 hr.2
  let C := π * (1-cos ρ)^2 / sin ρ
  have hC : 0 < C := div_pos (mul_pos pi_pos (sq_pos_of_pos (sub_pos.mpr hc))) ht
  have ha : a = flux ρ (fun _ => a/C) := by
    rw [Cap.uniform]
    exact (mul_div_cancel₀ a hC.ne').symm
  refine ⟨a/C,ha,?_⟩
  have he := Cap.cancel ρ (a/C)
  rw [← ha] at he
  rw [balance] at h he
  exact mul_left_cancel₀ (pow_ne_zero 2 (sub_pos.mpr hc).ne') ((sub_eq_zero.mp h).symm.trans
    (sub_eq_zero.mp he))

theorem transfer (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum u)
    (h : SphereLimit G X x) (ht : 0 < t)
    (j : Pair W u c b δ i o) (ha : Select.Aligned u t E₁)
    (hd : Uniform W G.vacuum X) (hx : Dyadic.Decay W x G.vacuum)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 π)
    (hc : Tendsto (fun n => balance ρ
      (innerForm W G.vacuum u (step t) c b i o (X n))
      (outerForm W G.vacuum u (step t) c b i o (X n))) atTop (𝓝 0)) :
    ∃ d, innerForm W G.vacuum u (step t) c b i o x = flux ρ (fun _ => d) ∧
      outerForm W G.vacuum u (step t) c b i o x = flux (π-ρ) (fun _ => d) := by
  have hs := m.scale
  obtain ⟨C,hC⟩ := h.prepare (s*6) (by positivity)
  have h₁ : Stream (W (ball 0 6)) G.vacuum X x C := by
    rw [Scalar.position hs,smul_zero]
    exact hC
  obtain ⟨D,hD⟩ := h.outside m.net m.circles (s • c) (mul_pos hs j.target.positive)
  have h₂ : Stream (W E₁).commutant G.vacuum X x D := by
    rw [Scalar.position hs]
    exact hD
  have f := m.net.placed hs
  have hb := Quest.room f j.target.ratio
  have hi := f.planar.isotone (ball_subset_ball (x := c) j.cuts.lower.le)
  have ho' := f.planar.isotone (ball_subset_ball (x := c) j.cuts.upper.le)
  have hm := h₁.relative hΩ ((ho'.trans (f.planar.isotone j.room)).trans hb.inside)
  have h₃ := inner m hr hΩ hy ho h₁ ht j ha hb hd hx
  have h₄ := (h₃.sub hm).add (h₂.relative hΩ le_rfl)
  have h₅ : Tendsto (fun n => outerForm W G.vacuum u (step t) c b i o (X n)) atTop
      (𝓝 (outerForm W G.vacuum u (step t) c b i o x)) := by
    rw [pair W c hi ho' hΩ h₁.unit]
    exact h₄.congr fun n => (pair W c hi ho' hΩ (h₁.units n) u _).symm
  exact fluxes hρ (tendsto_nhds_unique ((h₃.const_mul ((1+cos ρ)^2)).sub
    (h₅.const_mul ((1-cos ρ)^2))) hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
