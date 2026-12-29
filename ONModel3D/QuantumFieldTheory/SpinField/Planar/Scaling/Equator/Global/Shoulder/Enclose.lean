module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the first dyadic interval to contain the original tip,
then move the difference between the true cut and the interpolants
into the observed patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

namespace Read

open Tent Crown
variable {S : Finset Sweep.Site → ℝ} {x L d K M b α : ℝ} {j : ℕ}
    {f p : ℝ → ℝ}

variable {A X : Set ℂ} {ε τ : ℝ}

theorem inner (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (hε : 0 < ε) (hc : 2*ε*L < d/2) (ht : d^2/L = 16*ε*L) :
    box ⟨x,f x⟩ (2*ε*L) (2*ε*L) ⊆ belt f L d K M x := by
  intro z hz
  have hl := hd.trans_le hL
  have hr : |z.re-x| < 2*ε*L := hz.1
  have hi : |z.im-f x| < 2*ε*L := hz.2
  have hu : |z.re-x| < d := by linarith only [hr,hc,hd]
  have hf := mul_le_mul_of_nonneg_right (Section.factor_ge hK hM) hd.le
  refine ⟨⟨hu,hi.trans_le (by linarith only [hc,hf,hd])⟩,?_⟩
  have hj : |z.re-x| ∈ Ico (node d 0) (node d (0+1)) := by
    rw [node_zero]
    refine ⟨abs_nonneg _,(hr.trans hc).trans_eq ?_⟩
    simpa only [node_zero,sub_zero,scale_zero] using (node_step d 0).symm
  obtain ⟨σ,hσ,hj'⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      σ*(z.re-x) ∈ Ico (node d 0) (node d (0+1)) := by
    rcases le_total 0 (z.re-x) with hg|hg
    · exact ⟨1,.inl rfl,by rwa [one_mul,← abs_of_nonneg hg]⟩
    exact ⟨-1,.inr rfl,by rwa [neg_one_mul,← abs_of_nonpos hg]⟩

  have hg := between h hK hM hd hL hσ hj'
  rw [scale_zero, mul_div_assoc,ht] at hg
  have hw := Section.span h hK hd hL hu (show |x-x| < d by simpa using hd)
  have hh := hw.trans (mul_le_mul_of_nonneg_left hr.le (by positivity))
  have h₁ := mul_pos hε hl
  have h₂ := mul_nonneg hK h₁.le
  have hi' := abs_lt.mp hi
  have hh' := abs_le.mp hh
  constructor <;> linarith only [hg.1,hg.2,hi'.1,hi'.2,hh'.1,hh'.2,h₁,h₂]

theorem enclose (hs : Submodular S) (he : ExteriorMonotone S)
    (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (hε : 0 < ε) (hc : 2*ε*L < d/2) (ht : d^2/L = 16*ε*L)
    (hroom : 4*Section.factor K M*d ≤ τ*L) (ha : Cut f A) (hx : Sweep.Window X)
    (hi : X ⊆ box ⟨x,f x⟩ (2*ε*L) (2*ε*L)) :
    fee S (box ⟨x,f x⟩ (τ*L) (τ*L)) X A ≤
      fee S (frame f x d K M) (belt f L d K M x) (cut f L d M x 0) := by
  have hf := mul_le_mul_of_nonneg_right (Section.factor_ge hK hM) hd.le
  refine localize hs he (window_box ..) (window_frame ..) hx (window_belt ..)
    ha.measurable (measurable_cut ..) ?_ (hi.trans (inner h hK hM hd hL hε hc ht))
    inter_subset_left ?_
  · exact fun _ hz =>
      ⟨hz.1.trans_le (by linarith only [hf,hd,hroom]),hz.2.trans_le hroom⟩
  intro z hz hn
  have hv := order h hK hM hd hL z.re hz.1
  change z.im < Section.base f L d M x 0 z.re ↔ z ∈ A
  rw [Section.base,node_zero,ite_eq_right (not_lt.mpr (abs_nonneg _))]
  exact ⟨fun hl => ha.below z (hl.trans hv.1),fun hm =>
    lt_of_not_ge fun hl => hn ⟨hz,hl,(ha.above z hm).trans_lt hv.2⟩⟩

end Read

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
