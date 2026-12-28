module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.PairLabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Price

/-! A bounded interval of earlier scales for the two-label tests
suffices to bound the price at all peaks. The nearer edge of this
interval is chosen first, independently of its farther edge. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Filter Critical StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open Weak (Peak quotient level)
open Weak.Choose (width)
open Weak.Lower (portion portion_pos expense)

def Nearby (c ξ H : ℝ) (l L B : ℕ) : Prop :=
  ∀ a : ℕ, ∃ b : ℕ, ∃ R ≥ (0:ℝ), ∀ β : Band, ∀ i : ℕ, Peak β i →
    R < quotient β (2^i) → ∃ j : ℕ, j+a ≤ i ∧ i ≤ j+b ∧ Inner β c (2^j) ∧
      ∀ᶠ N in atTop, PairLabel β ξ H N (2^i) (2^j) l L B

variable {c ξ H : ℝ} {l L B D M : ℕ}

theorem Nearby.peaks (h : Nearby c ξ H l L B) (hc : 0 < c) (hξ : 0 < ξ) (hH : 0 < H)
    (hu : ξ * (127:ℝ)^3 ≤ portion B/8) (hcov : Cover D) (hD : 1 ≤ D) (hl : D+3 ≤ l)
    (hL : 6 ≤ L) (hl' : l < L) (a : Scale L B M)
    (he : ∀ β : Band, ∀ t : ℕ, 1 ≤ t →
      12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hy : ∀ β ∈ Set.Ioc 0 betaChi, ∀ i : ℕ, Peak β i → ∀ t : ℕ, 1 ≤ t → M*t ≤ 2^i →
      2 * ((L:ℝ)+3)^2 * slidingConstant * X β t ≤ portion B/8 * X β (2^i)) :
    ∃ K R : ℝ, 0 < K ∧ 0 ≤ R ∧ Peaks K R l := by
  obtain ⟨C,hC,hp⟩ := peak_induction (by omega : 4 ≤ l)
  have hB := portion_pos (show 1 ≤ B from (by decide : 1 ≤ 6).trans a.six)
  obtain ⟨n,hn,hd⟩ := delay hB (factor c) ξ H C L (max M (width L))
  have hn₀ : 0 < n := by
    by_contra! hh
    rw [show n = 0 by omega,pow_zero] at hn
    have hm := a.six.trans a.room
    omega
  obtain ⟨b,R,hR,hr⟩ := h n
  obtain ⟨A,hA,hi⟩ := hp R hR
  obtain ⟨Y,hY,hk⟩ := hd b
  let K := max A Y
  have hK : 0 < K := hA.trans_le (le_max_left ..)
  refine ⟨K,R,hK,hR,hi K (le_max_left ..) ?_⟩
  intro β i hpeak hq hprev
  obtain ⟨j,hj,hij,hinner,hlabels⟩ := hr β i hpeak hq
  have ht : 1 ≤ 2^j := one_le_pow₀ one_le_two
  have hs : 2^n * 2^j ≤ (2:ℕ)^i := by
    rw [mul_comm,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hj
  have hmt := (Nat.mul_le_mul_right (2^j) ((le_max_left ..).trans hn)).trans hs
  have hwt := (Nat.mul_le_mul_right (2^j) ((le_max_right ..).trans hn)).trans hs
  have earlier := hprev j (by omega)
  have hy' := hy β (in_band β.property) i hpeak _ ht hmt
  have hcost := hk K (le_max_right ..) i j hj hij
  refine Eventually.mono (Eventually.and earlier hlabels) fun N hu' => ?_
  exact (hu'.1.jump a hcov hD hl hL hl' ht hmt hwt hpeak hinner hc
    (he β _ ht) hH (mul_nonneg (zero_le_one.trans hC) hK.le) hξ hu hy' hu'.2).mono hcost

theorem growth_of_nearby (ht : Current.BoundedTwist) (hc : 0 < c)
    (h : ∀ l : ℕ, 4 ≤ l → ∀ᶠ L in atTop,
      ∀ B : ℕ, 6 ≤ B → 54 * slidingConstant * expense ≤ B →
      ∃ ξ H : ℝ, 0 < ξ ∧ 0 < H ∧ ξ * (127:ℝ)^3 ≤ portion B/8 ∧ Nearby c ξ H l L B) :
    ∃ η > (0:ℝ), ∃ k > (0:ℝ), ∃ C > (0:ℝ), Reheat.Growth η k C := by
  obtain ⟨D,hD,hcov⟩ := cover ht
  obtain ⟨T,hT,he⟩ := enlargement hc
  have hl : 4 ≤ D+3 := by omega
  obtain ⟨L,h0,h1,h2⟩ := ((h _ hl).and ((eventually_ge_atTop T).and
    (eventually_gt_atTop (D+3)))).exists
  obtain ⟨B,M,a,hy⟩ := separation L
  obtain ⟨ξ,H,hξ,hH,hu,ha⟩ := h0 B a.six a.paid
  obtain ⟨K,R,hK,hR,hp⟩ := ha.peaks hc hξ hH hu hcov hD le_rfl
    (hT.trans h1) h2 a (he L h1) hy
  exact hp.growth ht hl hK.le hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
