module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Price
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Opening the slit with the same prior for both remote observations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}
open Window.Pulse
open Envelope

/-- The cost of the two endpoints is proportional to the square root of
their depth. The measured slit width is selected only after this depth has
been fixed. -/
theorem small (h : Box S Λ R) (ht : TranslationInvariant S) (hn : Narrow Λ R)
    (hj : Local S C d) (hc : 0 < C) (hd : 0 < d) : Small S := by
  intro l hl hu η hη
  let b := S {0}
  have hb : 0 ≤ b := h.positive _
  let K := 12800*C + 174080*b*d^2
  have hk : 0 < K := by unfold K; positivity
  let s := min (1/65536) (min (l/7) (η/2/K))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/65536 := min_le_left ..
  have hp : s ≤ l/7 := (min_le_right ..).trans (min_le_left ..)
  have h₀ : 7*s ≤ l := by linarith only [hp]
  have h₁ : K*s ≤ η/2 := (le_div_iff₀' hk).mp ((min_le_right ..).trans (min_le_right ..))
  have hx : s^2/4 ≤ 1/8 := by nlinarith only [hs,hs']
  have hy : s^2/4 ≤ l := by nlinarith only [hs,hs',h₀]
  have hn' : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo 0 (min l (s^2/4/8)) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨e,he,hm⟩ := (hn'.and
    (hn (s^2/4) (by positivity) hx (η/4) (by positivity))).exists
  refine ⟨e,he.1,(lt_min_iff.mp he.2).1,?_⟩
  filter_upwards [hm,eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop hs).eventually_ge_atTop d] with r hr hpos hw B hB hW
  have hh := hj (r/2) (half_pos hpos) B hB (by rwa [show 2*(r/2) = r by ring])
  have hv := cost hpos hs hs' h₀ (by positivity) hd hw hh (h.entropy ht) h.exterior e
  have ha := middle_le h hpos hy hu (lt_min_iff.mp he.2).2.le hr
  refine (ha.trans (add_le_add hv le_rfl)).trans ?_
  have ha' : 0 ≤ b*d^2*s*B := by positivity
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1+B)
  unfold K at h₂
  unfold b at h₂ ha'
  linarith only [h₂,ha',mul_nonneg hη.le hB]

theorem slit {c D : ℝ} (h : Box S Λ R) (ht : TranslationInvariant S) (hn : Narrow Λ R)
    (hj : Local S C d) (hc : 0 < C) (hd : 0 < d)
    (hc' : 0 ≤ c) (hw : ∀ᵐ ω ∂law, Tube.Box.Bound Λ R ω c D) :
    Slit S := (small h ht hn hj hc hd).slit hj hc hd h ht hc' hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
