module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Barrier.Charge

/-! First remove the physical box with the frame and its measured
cuts fixed. Then integrate the two remaining sets on the common
rotated and translated lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Barrier

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Window.Pulse.Tube.Box (Bound)


variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {C d₀ P D L : ℝ}

theorem finite (h : Box S Λ R) (hw : Bound Λ R ω C d₀) (hc : 0 ≤ C)
    (hd : 0 < D) (h₀ : d₀ ≤ D) (hp : D ≤ P) (hL : 3*P ≤ L)
    {A B : Finset Sweep.Site}
    (hx : ∀ i ∈ A, -L ≤ (position ω i).re ∧ (position ω i).re ≤ -D ∧ |(position ω i).im| ≤ P)
    (hy : ∀ i ∈ B, 0 ≤ (position ω i).re) :
    cmi S A ∅ B ≤ cost C P D L := by
  apply le_of_tendsto (h.tendsto_info A B)
  filter_upwards [frame hw hd h₀ hp hL,h.finite,h.grow.eventually_ge_atTop A,
    h.grow.eventually_ge_atTop B] with k hk hm ha hb
  exact charge hk hm hc hd hp hL ha hb hx hy

theorem average_bound (h : Box S Λ R) (hw : ∀ᵐ ω ∂Sweep.law, Bound Λ R ω C d₀) (hc : 0 ≤ C)
    (hd : 0 < D) (h₀ : d₀ ≤ D) (hp : D ≤ P) (hL : 3*P ≤ L)
    {A B : Set ℂ} (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hx : ∀ z ∈ A, -L ≤ z.re ∧ z.re ≤ -D ∧ |z.im| ≤ P) (hy : ∀ z ∈ B, 0 ≤ z.re) :
    mutualCost S A B ≤ cost C P D L := by
  obtain ⟨hi,he⟩ := sampleInfo_average h.empty ha hb
  rw [mutualCost, ← he]
  refine (integral_mono_ae hi (integrable_const (cost C P D L)) ?_).trans_eq (by simp)
  filter_upwards [hw] with ω hω
  exact finite h hω hc hd h₀ hp hL
    (fun _ hi => hx _ ((mem_sites ha.bounded).mp hi))
    (fun _ hi => hy _ ((mem_sites hb.bounded).mp hi))

theorem long (h : Box S Λ R) (hw : ∀ᵐ ω ∂Sweep.law, Bound Λ R ω C d₀) (hc : 0 ≤ C)
    {p e r : ℝ} (hp : 4 ≤ p) (he : 0 < e) (he' : e ≤ 1) (hr : 0 < r)
    (hr' : d₀ ≤ e*r) {A B : Set ℂ} (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hx : ∀ z ∈ A, -((p^2+1)*r) ≤ z.re ∧ z.re ≤ -(e*r) ∧ |z.im| ≤ r)
    (hy : ∀ z ∈ B, 0 ≤ z.re) :
    mutualCost S A B ≤ C * (14 + p + 2*p/e) := by
  have hp' : 1 ≤ p := by linarith
  have hpos := zero_lt_one.trans_le hp'
  have hL : 3*(p*r) ≤ (p^2+1)*r := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hr.le
  refine (average_bound h hw hc (mul_pos he hr) hr'
    (mul_le_mul_of_nonneg_right (he'.trans hp') hr.le) hL ha hb ?_ hy).trans ?_
  · intro z hz
    obtain ⟨hx₁,hx₂,hx₃⟩ := hx z hz
    exact ⟨hx₁,hx₂,hx₃.trans (le_mul_of_one_le_left hr.le hp')⟩
  apply mul_le_mul_of_nonneg_left _ hc
  rw [← mul_assoc,mul_div_mul_right _ _ hr.ne',mul_div_mul_right _ _ hr.ne',
    add_div,sq, mul_div_cancel_right₀ _ hpos.ne']
  linarith only [(div_le_one hpos).mpr hp']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Barrier
end
