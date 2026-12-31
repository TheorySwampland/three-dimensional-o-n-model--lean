module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A region in one fixed window has bounded strip span at its initial resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric
open Refined.Cell (tile index Resolves algebra envelope sheets index_mono index_inter index_sdiff)
open Refined.Refinement (live mem_live live_algebra Ignores)
open Refined.Reading (Mesh value)
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt mutualInfo)
open Corner.Mix (reading)
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {F E W V : Set ℂ} {κ a s : ℝ} {f : Finset (Finset ι) → ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

local notation "𝓒" => envelope κ
local notation "𝓘" => index 𝓒 D
local notation "𝓐" => algebra M 𝓒 D

open Refined.Section (distance size Bound Named Radials Lines)
open Refined.Refinement (Extends forget lift)
open Refined.Boundary (factor digits)

variable {u : ℂ} {b : ℝ}

private theorem identical (m : Mesh M x Ω κ a D f) : Extends M 𝓒 D D id :=
  ⟨m.chart,m.chart,fun _ => rfl⟩

private theorem unchanged (κ a : ℝ) (D : ι → Set ℂ) :
    Refinement.lift (sheets κ a D) (Refinement.forget (id : ι → ι)) = sheets κ a D := by
  have hid : Refinement.forget (id : ι → ι) = id := by
    funext S
    ext i
    rw [Refinement.mem_forget]
    rfl
  rw [hid]
  rfl

theorem coarse (m : Mesh M x Ω κ a D f) (hd : Resolves 𝓒 D E)
    (hr : Radials 𝓒 D a) (he : E ⊆ closedBall u (20*a)) (hb : 0 ≤ b)
    (hc : Bound M x Ω 𝓒 E (2*a) a b) :
    |energy κ a D f E| ≤ factor 40 * b := by
  have h₁ : distance (2*a) a = 3*(a/8) := by
    rw [distance,min_eq_right (by linarith only [m.step])]
  have h₂ : Section.size (2*a) a = 40*a := by
    rw [Section.size,max_eq_left (by linarith only [m.step])]
    ring
  have hp := Boundary.position (identical m) m.ratio m.step m.fine
  rw [unchanged] at hp
  have ht : Lines 𝓒 D E (2*a) a (sheets κ a D) := by
    rw [← unchanged]
    exact Section.radial_grid (identical m) hr m.step (.inr rfl)
  have hv : Parity.Tested 𝓐 x Ω (Cell.apart (tile 𝓒 D) (distance (2*a) a)) f := by
    rw [h₁]
    exact m.tested
  have hw : Named 𝓒 D E (2*a) a 6 (𝓘 E) :=
    (Named.test m.chart.open_base hd (by simp : 𝓘 E ∈
      ({𝓘 E,(𝓘 E)ᶜ,∅,Finset.univ} : Finset (Finset (Finset ι))))).more (by decide)
  have hn : Section.Narrow 𝓒 D (2*a) a (𝓘 E) := by
    intro i hi j hj z hz v hv
    rw [h₂]
    linarith only [mem_closedBall.mp (he (hd.piece hi hz)),
      mem_closedBall.mp (he (hd.piece hj hv)),dist_triangle_right z v u]
  have hq := hc.local_window m.chart hv hw hn
    (by rw [h₁]; exact Refinement.compatible m) ht
  refine hq.bound (c := digits a u) ?_ hb
  intro i hi
  apply hp.near (mem_live.mpr ((Cell.mem_index.mp hi).mono inter_subset_left))
  exact (mem_closedBall.mp (he (Cell.anchor_inside hd hi))).trans (by linarith only [m.step])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
