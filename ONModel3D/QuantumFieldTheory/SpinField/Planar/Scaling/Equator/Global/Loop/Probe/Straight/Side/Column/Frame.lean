module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Frame
public import UniqueCFT.Entropy.SweepAnnulus

/-! A bound on the clipped experiment, eventually in almost every
frame, gives a bound on the mutual cost of the two bounded windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Column

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open Window.Pulse

open UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {P Q : Set ℂ}

theorem clip_limit (h : Tube.Box S U R) (hp : Window P) (ω : Circle × ℂ) :
    Tendsto (fun k => R k ∅ (clip (U k) (position ω) P)) atTop (𝓝 (S (sites ω P))) := by
  refine (h.read _).congr' ?_
  filter_upwards [Crown.clip_eventually h hp.bounded ω] with k hk
  rw [hk]

theorem mutual_le_of_budget (h : Tube.Box S U R) (hp : Window P) (hq : Window Q) {K : ℝ}
    (hb : ∀ᵐ ω ∂law, ∀ᶠ k in atTop, Budget (U k) (R k)
      (clip (U k) (position ω) P) (clip (U k) (position ω) Q) K) :
    mutualCost S P Q ≤ K := by
  have he : ∀ᵐ ω ∂law, S (sites ω P) + S (sites ω Q) - S (sites ω (P ∪ Q)) ≤ K := by
    filter_upwards [hb] with ω hω
    have hi := Crown.frame_limit h hp window_empty hq ω
    have hz : sites ω ∅ = ∅ := by
      ext i
      simp only [mem_sites window_empty.bounded,notMem_empty,Finset.notMem_empty]
    rw [hz,cmi,Finset.empty_union,Finset.union_empty,h.empty,sub_zero] at hi
    rw [sites_union hp.bounded hq.bounded]
    apply le_of_tendsto hi
    filter_upwards [hω] with k hk
    have ht := hk.bound ∅ (Finset.empty_subset _)
    have hz' : clip (U k) (position ω) ∅ = ∅ := by
      ext i
      simp [mem_clip]
    rw [hz']
    simpa only [info,Finset.sdiff_empty] using ht
  have h₁ := integrable_sites S hp
  have h₂ := integrable_sites S hq
  have h₃ := integrable_sites S (hp.union hq)
  have hv := integral_mono_ae ((h₁.add h₂).sub h₃) (integrable_const K) he
  rw [integral_sub' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const,probReal_univ,one_smul] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Column
end
