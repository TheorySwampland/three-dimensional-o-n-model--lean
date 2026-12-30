module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import Mathlib.Tactic.Positivity

/-! Cover a full box by a logarithmic chain of local readings. For a volume estimate no comparison between the two initial laws is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Meet.Reading (record)
open NonGaussian (betaChi)
open Real

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m M k : ℕ} {r : Route A (Word A m)}
    {η κ d Q e j c : ℝ} {p q : ℕ → Letters A}

namespace Rate

def price (u : Rate ν η M) (d : ℝ) (k : ℕ) (level drift c : ℝ) : Price :=
  ⟨u.h d,k,d^(-(1/9:ℝ)),u.error d,d^(6*(M:ℝ)),level,drift,c⟩

def whole (u : Rate ν η M) (d : ℝ) := u.price d ⌈d^(-(1/9:ℝ))⌉₊ 0 1 0

theorem whole_paid (u : Rate ν η M) (r : Route A (Word A m)) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Paid ν (u.whole d) r := by
  apply eventually_paid (w := u.whole)
  intro F B _ _ _ _ _ _ _ _
  filter_upwards [u.small (Fintype.card F)] with d hd
  exact Safe.full hd (Nat.le_ceil _) le_rfl

variable {u : Rate ν η M}

theorem schedule (hm : 1 ≤ m) (hd : 0 < d) (hs : Screening ν η (u.h d) (u.error d))
    (ha : Paid ν (u.price d k e j c) r) :
    Schedule ν m r η (u.price d k e j c) (radius m r.length (u.h d)) :=
  ⟨hm,Real.rpow_nonneg hd.le _,hs,ha,Nat.le_add_right _ _,Nat.le_add_left _ _⟩

omit [Nonempty A] in
private theorem unit (p q : Letters A) (n : ℕ) :
    (record p q (box n)).moment 2 ≤ 1 := by
  have h := Report.moment_le (by decide : 0 < 2) 0 p q n
  rw [pow_zero,one_mul] at h
  exact h.trans (pow_le_one₀ (distance_nonneg ..) (distance_le_one ..))

theorem entire (hm : 1 ≤ m) (hκ : 0 < κ)
    (hf : Frame r.length (radius m r.length (u.h d)) (u.h d) d Q)
    (hs : Screening ν η (u.h d) (u.error d)) (ha : Paid ν (u.whole d) r)
    (hp : Backed ν m r η κ (u.h d) p) (hq : Backed ν m r η κ (u.h d) q)
    {W : Finset Site} (hW : W ⊆ box (outer d)) :
    ∃ k : ℕ, Cover p q (radius m r.length (u.h d)) (u.h d) (record (p 0) (q 0) W)
      (length r.length (u.h d) W) (d^(6*(M:ℝ))) 0 0 k := by
  have a := schedule (u := u) hm hf.pos hs ha
  have hb := a.build hκ hp hq (fun _ _ => unit ..)
    (hW.trans (Critical.Cut.box_subset hf.reaches)) (hf.fits hW)
  exact ⟨_,Built.full hb⟩

end Rate

/-- The largest box needed by reflection, with a logarithmic local volume and depth. -/
theorem full (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ (m : ℕ), 1 ≤ m → ∀ (r : Route A (Word A m)) {η κ : ℝ}, η ≤ δ → 0 < κ →
    ∃ C ≥ (1:ℝ), ∃ J : ℕ, ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ j K : ℕ,
      (K:ℝ) ≤ C*(1-log d) ∧ (((2*j+1:ℕ):ℝ)^3) ≤ C*(1-log d)^J ∧
      ∀ p q : ℕ → Letters A, Backed ν m r η κ K p → Backed ν m r η κ K q →
      ∃ (N : ℝ) (k : ℕ), N ≤ C*(1-log d)^J*d^(-(1/10:ℝ)) ∧
        Cover p q j K (record (p 0) (q 0) (box (8*⌊d^(-(1/30:ℝ))⌋₊))) N (d^6) 0 0 k := by
  obtain ⟨δ,hδ,h⟩ := rates hν
  refine ⟨δ,hδ,?_⟩
  intro m hm r η κ hη hκ
  obtain ⟨u⟩ := h hη 1
  obtain ⟨C,hC,J,hF⟩ := u.layout m r.length
  refine ⟨C,hC,J,?_⟩
  filter_upwards [hF,u.screen,u.whole_paid r] with d hf hs ha
  obtain ⟨hlin,hf⟩ := hf
  refine ⟨radius m r.length (u.h d),u.h d,hlin,?_,?_⟩
  · simpa only [volume,Nat.cast_pow] using hf.volume
  intro p q hp hq
  obtain ⟨k,hk⟩ := Rate.entire (u := u) hm hκ hf hs ha hp hq (W := box (outer d)) Subset.rfl
  have h₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hf.pos hf.small
    (by norm_num : -(1/10:ℝ) ≤ 0)
  refine ⟨_,k,hf.bill h₁ (outer_size hf.pos hf.small),?_⟩
  rw [show 6*(((1:ℕ):ℝ)) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hk
  exact hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
