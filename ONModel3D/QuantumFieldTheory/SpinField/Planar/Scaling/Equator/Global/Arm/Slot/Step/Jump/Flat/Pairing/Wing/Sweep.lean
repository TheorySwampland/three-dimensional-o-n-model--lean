module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Wing.Finite
import Mathlib.Tactic.Linarith

/-! On a common finite exhaustion, evaluate both advances over the
same lower band. Enlarging the upper test can only increase its charge,
so the difference of the two sweep limits bounds the finite test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing.Wing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)
open Incidence

variable {S : Finset Sweep.Site → ℝ} {b R e T H A C : ℝ}

open TwoSided

def bill (S : Finset Sweep.Site → ℝ) (T H A : ℝ) (g : ℝ → ℝ) (n : ℕ × ℕ) :=
  average S (J T H 0 (2*A) g ∩ cut T H n) - average S (J T H 0 A g ∩ cut T H n)

theorem bare (hs : StripEntropy S b) (hT : 0 < T) (ha : 0 < A) :
    Tendsto (bill S T 0 A (fun _ => 0)) atTop
      (𝓝 (∫ s in Ioo A (2*A), ∫ y in Ioo (-T) 0, pBase S T 0 s y)) := by
  have hu : U 0 (fun _ => 0) = ∅ := by
    ext z
    exact iff_of_false (fun h => h.1.not_ge h.2.1.le) (notMem_empty _)
  let g := fun _ : ℝ => (0:ℝ)
  have hab : A ≤ 2*A := by linarith only [ha]
  have hx : J T 0 0 A g ∪ Advance.band T 0 A (2*A) ⊆ Flux.window (T+0) := by
    rw [Advance.union_band hab]
    intro z hz
    change |z.im| < T+0
    rcases hz with hz | hz
    · exact abs_lt.mpr ⟨by linarith only [hz.1],by linarith only [hz.2.1,hT]⟩
    exact False.elim (hz.1.not_ge hz.2.1.le)
  have hl := Flux.tendsto_sweep hs.submod hs.translate hs.site (Advance.window_band ..)
    (measurable_J T 0 0 A (f := g) measurable_const) (Advance.disjoint ..)
    (Advance.measurable_time 0) (Advance.untied ..) hx
  rw [Advance.union_band hab] at hl
  have hi : (∫ z in Advance.band T 0 A (2*A), TwoSided.inside S (J T 0 0 (Advance.time 0 z) g) z) =
      ∫ z in Advance.band T 0 A (2*A),
        TwoSided.inside S (history (Advance.band T 0 A (2*A)) (J T 0 0 A g) (Advance.time 0) z) z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (Advance.window_band T 0 A (2*A)).measurable] with z hz
    rw [Advance.past hz]
  rw [← hi,Advance.slice hs.site (g := g) measurable_const] at hl
  change Tendsto (fun n => bill S T 0 A (fun _ => 0) n) atTop _
  simpa only [bill,cut,g,pNeg,J,hu,union_empty,pBase] using hl

theorem bill_limit (hs : StripEntropy S b) (hT : 0 < T) (hH : 0 < H) (ha : 0 < A)
    {g : ℝ → ℝ} (hg : Measurable g) :
    Tendsto (fun n => bill S T 0 A (fun _ => 0) n - bill S T H A g n) atTop
      (𝓝 (W S T H 0 A (2*A) g)) := by
  have hl := Advance.lower_limit hs hT hH (show A ≤ 2*A by linarith) hg 0
  rw [Advance.slice hs.site hg] at hl
  rw [W_eq hs.site hg]
  exact (bare hs hT ha).sub hl

theorem bill_eq (S : Finset Sweep.Site → ℝ) (ha : 0 < A)
    {g : ℝ → ℝ} {n : ℕ × ℕ}
    (hn : Advance.band T 0 A (2*A) ⊆ cut T H n) :
    bill S T H A g n =
      average S (Advance.band T 0 A (2*A) ∪ (J T H 0 A g ∩ cut T H n)) -
      average S (J T H 0 A g ∩ cut T H n) := by
  rw [bill,← Advance.union_band (by linarith only [ha] : A ≤ 2*A),
    union_inter_distrib_right,inter_eq_left.mpr hn,union_comm]

theorem finite_le (hs : StripEntropy S b) (ha : 0 < A)
    {g : ℝ → ℝ} (hg : Measurable g) (hX : test R e A ⊆ U H g)
    {n : ℕ × ℕ} (hn : Advance.band T 0 A (2*A) ⊆ cut T H n)
    (hm : Advance.band T 0 A (2*A) ⊆ cut T 0 n)
    (hx : test R e A ⊆ cut T H n) (hT : 0 < T) (hH : 0 < H) :
    charge S (Advance.band T 0 A (2*A)) (Incidence.D T 0 A ∩ cut T H n) (test R e A) ≤
      bill S T 0 A (fun _ => 0) n - bill S T H A g n := by
  let D := Incidence.D T 0 A ∩ cut T H n
  let B := Advance.band T 0 A (2*A)
  let K := J T H 0 A g ∩ cut T H n
  have hd : Sweep.Window D :=
    ⟨(Incidence.measurable_D ..).inter (window_cut ..).measurable,
      (window_cut ..).bounded.subset inter_subset_right⟩
  have hk : Sweep.Window K :=
    ⟨(measurable_J T H 0 A hg).inter (window_cut ..).measurable,
      (window_cut ..).bounded.subset inter_subset_right⟩
  have h₀ : J T 0 0 A (fun _ => 0) ∩ cut T 0 n = D := by
    ext z
    simp only [D,J,Incidence.D,U,cut,Flux.exhaust,Flux.slab,strip,mem_inter_iff,mem_union,
      mem_ofPred_eq,abs_lt,add_zero]
    grind
  have hf := Buffer.forward hs.submod (Advance.window_band T 0 A (2*A))
    (hd.union (window_test R e A)) hk (by
      rintro z (hz|hz)
      · exact ⟨Or.inl hz.1,hz.2⟩
      exact ⟨Or.inr (hX hz),hx hz⟩)
    ((Advance.disjoint T H 0 A (2*A) g).mono_right inter_subset_left)
  rw [bill_eq S ha hm,bill_eq S ha hn,h₀,
    Slot.charge_eq S (Advance.window_band ..) hd (window_test ..),union_assoc]
  unfold K at hf
  linarith only [hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing.Wing
end
