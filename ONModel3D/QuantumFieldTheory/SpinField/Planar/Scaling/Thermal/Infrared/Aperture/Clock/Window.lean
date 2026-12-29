module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock.Square
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Only the two magnetic growth powers are used here. They give
the historical charge envelope for the physical diagonal labels
up to the radius under consideration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock

open Filter
open scoped Topology InnerProductSpace

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Length.Arrival
open Newton.Contact (Roots)
open Current.Twist.Row
open Current.Twist.Row.Aperture.Time (clear_small step_out place_inside)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Scaling.Record.Contact (clock)
open scoped ENNReal Classical

variable {β : Band} {N i j l L t R : ℕ} {a b : ↥(box N)} {z u : Site}
    {q : ↥(box N) → ℝ} {K C U k e c η F : ℝ}

local notation "ν" => XY.freeState β
local notation "G" => graph β N

theorem squares {A : ℝ} (hl : 4 ≤ l) (hK : 0 ≤ K) (hr : Roots 1 K l)
    (hd : Density 1 c) (hc : 0 < c)
    (hg : Reheat.Growth η A C) (hA : 0 < A) (hη : 0 < η) (hη' : η ≤ 1/4) :
    ∃ L : ℕ, 12 ≤ L ∧ ∃ U > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ b : Band,
      (2:ℝ)^j * m b ≤ 1 → ∀ᶠ N in atTop, Square b N L j U := by
  obtain ⟨F,hF,hf⟩ := Length.Marked.Transfer.uniform
    (by positivity : 0 < 1/2+η) (by linarith only [hη'] : 1/2+η < 1)
    (by linarith only [hη] : 3-(1/2+η) < 23/8) (by norm_num) (inv_pos.mpr hA)
  obtain ⟨e,he,k,hk,L,hL,hw⟩ := Label.Diagonal.uniform (by norm_num : 0 ≤ (23:ℝ)/8)
    (by norm_num) hF
  let d := l + 8
  have hB : l+8 ≤ 2^d := d.lt_two_pow_self.le
  let U := max (e/c * Linear.price K (2^d)^2) (max k (16*k^2))
  have hkU : k ≤ U := (le_max_left ..).trans (le_max_right ..)
  have hU := (zero_lt_one.trans_le hk).trans_le hkU
  refine ⟨L,hL,2 * U^3 * Label.Diagonal.cost k,
    mul_pos (by positivity) (Label.Diagonal.cost_pos hk),?_⟩
  filter_upwards [eventually_ge_atTop d] with j hj b hm
  have ht : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hm' : (↑((2:ℕ)^j):ℝ) * m b ≤ 1 := by simpa using hm
  have hh := hg.history hA b.property hm'
  rw [show 3/2+η = 1+(1/2+η) by ring] at hh
  have hu := hf b j hh
  filter_upwards [hr b b.property (j-d) (dyadic_mono (in_band b.property) (Nat.sub_le ..) hm)]
    with N hN
  refine square hl hK hN hB (by rw [← pow_add,Nat.add_sub_of_le hj]) hL he hc
    (hd b b.property _ ht hm') (le_max_left ..) hkU
    ((le_max_right ..).trans (le_max_right ..)) ?_
  intro q z hq
  exact (hw k le_rfl L le_rfl).1 b _ ht hu N z 0 q
    (by simpa only [add_zero] using hq) (box (3*2^j))
    (fun x hx => Jump.mem_tile.mpr (by rwa [sub_zero])) (Jump.tile_size ht).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock
end
