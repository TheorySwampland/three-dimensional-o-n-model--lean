module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Delays
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Mass

/-! Recover the temperature-band peak test from the superlinear
screen at a violation and two physical labels at a strict charge
drop. The price factor of the violation precedes all label choices. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Qualification (amplitude)
open Weak (Peak)
open Weak.Lower (portion portion_pos)
open Marked.Series (ratio)

def Produces (l : ℕ) (ρ F : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ ξ > (0:ℝ), ∃ ε > (0:ℝ), ∃ H : ℕ → ℝ, (∀ k, 0 < H k) ∧
    ∀ L ≥ L₀, l < L → ∀ (β : Band) (n i j k N B : ℕ),
      10 ≤ k → i + k = j → L * 2^j ≤ 2^n → Peak β n →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) F (2^i) →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) F (2^j) →
      ratio β j ≤ ε * ratio β i → PairLabel β ξ (H k) N (2^n) (2^j) l L B

def Histories (l : ℕ) : Prop :=
  ∀ C ≥ (1:ℝ), ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ β : Band, ∀ n K, 0 ≤ K →
    Violation β K C l n → Charge.Regular (X β) (1+δ) A (2^n)

variable {l D : ℕ}

theorem peaks_of_pairs (ht : Current.BoundedTwist) (hcov : Cover D)
    (hD : 1 ≤ D) (hl : D+3 ≤ l) (hreg : Histories l)
    (hpair : ∀ ρ : ℝ, 2 ≤ ρ → ρ < 3 → ∀ F ≥ (1:ℝ), Produces l ρ F) :
    ∃ K R : ℝ, 0 < K ∧ 0 ≤ R ∧ Peaks K R l := by
  by_contra hn
  obtain ⟨C,hC,hv⟩ := violations (by omega : 4 ≤ l) hn
  obtain ⟨δ,A,hδ,hA,hg⟩ := hreg C hC
  let α := min (δ/2) (1/2)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α < 1 := (min_le_right ..).trans_lt (by norm_num)
  have hαδ : α < δ := (min_le_left ..).trans_lt (half_lt_self hδ)
  let ρ := 3 - α/2
  have hρ : 3-α < ρ := by unfold ρ; linarith only [hα]
  have hr : ρ < 3 := by unfold ρ; linarith only [hα]
  obtain ⟨F,hF,hfall⟩ := Marked.Series.loss ht hα hα' hρ hr
  obtain ⟨L₀,hp⟩ := hpair ρ (by linarith only [hα',hρ]) hr F hF
  obtain ⟨c,hc,hi⟩ := Remote.peak
  obtain ⟨T,hT,he⟩ := enlargement hc
  let L := max L₀ (max T (l+1))
  have hl₀ : L₀ ≤ L := le_max_left ..
  have hL : T ≤ L := (le_max_left ..).trans (le_max_right ..)
  have hl' : l < L := Nat.lt_of_succ_le ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨B,M,a,hy⟩ := separation L
  have hB := portion_pos (show 1 ≤ B from (by decide : 1 ≤ 6).trans a.six)
  let ξ := portion B / 8 / (127:ℝ)^3
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hu : ξ * (127:ℝ)^3 ≤ portion B/8 := (div_mul_cancel₀ _ (by norm_num)).le
  obtain ⟨ε,hε,H,hH,hprod⟩ := hp ξ hξ
  obtain ⟨d,hd⟩ := gaps_after hC hv hc hξ H hH hu hcov hD hl
    (hT.trans hL) hl' a (he L hL) hy
  obtain ⟨R,_,hm⟩ := Weak.Peak.mass
  obtain ⟨b,hb⟩ := hfall ε hε δ hαδ A hA R (fun k => max L (d k))
  obtain ⟨K,hK,β,n,hbn,_,h,hn'⟩ := hd 0 le_rfl b
  obtain ⟨i,j,⟨hnb,hij,_,hj⟩,ha⟩ := hb β n hbn (hm β n h.peak) (hg β n K hK h)
  let k := j-i
  have hk : i + k = j := by unfold k; omega
  have hj₁ : j + d k ≤ n := (Nat.add_le_add_left (le_max_right ..) j).trans hj
  have hj₂ : j + L ≤ n := (Nat.add_le_add_left (le_max_left ..) j).trans hj
  have hm' : L * 2^j ≤ 2^n := by
    refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := L)).le).trans ?_
    rw [mul_comm,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hj₂
  obtain ⟨N,_,_,hfail⟩ := hn'.exists
  exact hfail k (by omega) j hj₁ (by omega) (hi β j (ha.peaks hα).2)
    (hprod L hl₀ hl' β n i j k N B (by omega) hk hm' h.peak ha.small ha.large ha.drop.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
