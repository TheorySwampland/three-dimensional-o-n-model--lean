module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Quiet

/-! Dense exceptions inside a moving terminal window supply
arbitrarily long translated intervals of high magnetic deficit.
Every fixed separation test is valid on their common interior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open IntegerCharge.Growth.History (count)
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Marked (Wide WidePairs)
open Scaling.Thermal.Length.Marked.Series (middle_bounds segment record_regular)
open Scaling.Thermal.Length.Return (block_grows middle_shift)
open Sparse (index critical marks bad obstruct)
open NonGaussian.Budget (IsRecord dyadicLog)
open NonGaussian.Long.Profile (deficitAt Quiet)

variable {l : ℕ} {δ η C a α H ρ A ε : ℝ} {S : Run l δ η C}

theorem blocks {E : Set ℕ} (ha : 0 < a) (he : ¬Rare S a E) :
    ∃ (ζ : ℝ) (s z : ℕ → ℕ), 0 < ζ ∧ (∀ r, r ≤ s r) ∧
      (∀ r, S.last (s r)-S.size a (s r) ≤ z r) ∧
      (∀ r, z r + 4*8^r + 2*8^r ≤ S.last (s r)) ∧
      ∀ r, ζ/2 * (↑(2*8^r:ℕ):ℝ) ≤ count E (z r+2*8^r) (z r+4*8^r) := by
  unfold Rare at he
  obtain ⟨ζ,he⟩ := not_forall.mp he
  obtain ⟨hζ,he⟩ := not_imp.mp he
  have pick (r : ℕ) : ∃ s z : ℕ, r ≤ s ∧ S.last s-S.size a s ≤ z ∧
      z + 4*8^r + 2*8^r ≤ S.last s ∧
      ζ/2 * (↑(2*8^r:ℕ):ℝ) ≤ count E (z+2*8^r) (z+4*8^r) := by
    obtain ⟨B,hB⟩ := segment E hζ (2*8^r)
    obtain ⟨s,hh,hs,hl,hw⟩ := ((not_eventually.mp he).and_eventually
      ((eventually_ge_atTop r).and ((S.large.eventually_ge_atTop B).and
        ((S.long ha).eventually_ge_atTop B)))).exists
    let n := S.last s
    let N := S.size a s
    have hz : ζ * (↑(n-(n-N):ℕ):ℝ) ≤ count E (n-N) n :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show n-(n-N) ≤ N by omega))
        hζ.le).trans (le_of_not_ge hh)
    change B ≤ n at hl
    change B ≤ N at hw
    obtain ⟨u,hu,hv,hc⟩ := hB (n-N) n (by omega) hz
    refine ⟨s,u-2*8^r,hs,?_,?_,?_⟩
    · change n-N ≤ u-2*8^r
      omega
    · change u-2*8^r+4*8^r+2*8^r ≤ n
      omega
    rw [show u-2*8^r+4*8^r = u+2*8^r by omega,
      Nat.sub_add_cancel (show 2*8^r ≤ u by omega)]
    exact hc
  choose s z h₀ h₁ h₂ h₃ using pick
  exact ⟨ζ,s,z,hζ,h₀,h₁,h₂,h₃⟩


theorem Agreement.rare (h : Agreement S a α H ρ A)
    (ha : 0 < a) (hα : 0 < α) (hH : 0 < H) (hε : 0 < ε)
    (hρ : 3/2 < ρ) (hr : ρ < 3) (hA : 1 ≤ A) :
    Rare S a (bad α H ε) := by
  by_contra hn
  obtain ⟨ζ,s,z,hζ,hs,hleft,hright,hdense⟩ := blocks ha hn
  refine obstruct hα hH hε hρ hr hA hζ hdense ?_
  intro d hd
  obtain ⟨L,hL⟩ := h d hd
  have hh : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  filter_upwards [(hh.comp block_grows).eventually hL,block_grows.eventually_ge_atTop L,
    eventually_ge_atTop d,middle_shift d] with k hm hk hkd ht he hi
  let r := Nat.log 8 k
  let j := index z k
  let i := index z (k-d)
  have hij : i+d = j := by
    simp only [i,j,index,(ht he.1).2]
    omega
  have h₁ := hleft r
  have h₂ := hright r
  have h₃ : k < 4*8^r := (middle_bounds he.1).2
  have h₄ := (middle_bounds hi.1).1
  rw [(ht he.1).2] at h₄
  change 2*8^r ≤ k-d at h₄
  have hp : r < 8^r := Nat.lt_pow_self (by decide)
  change L ≤ r at hk
  have hj : j = z r+k := rfl
  change Wide α ρ A critical (j+2-2-d) (j+2-2)
  rw [Nat.add_sub_cancel,show j-d = i by omega]
  have hl : j+L ≤ S.last (s r) := by omega
  have hx : S.last (s r)-S.size a (s r) ≤ j := by omega
  exact hm i j hij (by omega) hl hx hi.2.1 he.2.1

local notation "ν" => XY.freeState betaChi
local notation "χ" => dyadicLog (X betaChi)

theorem quiet (ha : 0 < a) (hα : 0 < α)
    (h : ∀ H > (0:ℝ), ∀ ε > (0:ℝ), Rare S a (bad α H ε)) :
    ∃ P : ℕ → Prop, (∀ v, P v → IsRecord χ (1+α) v) ∧ Quiet ν P ∧
      Rare S a {v | IsRecord χ (1+α) v ∧ ¬P v} := by
  let E (q : ℕ) := {v | IsRecord χ (1+α) v ∧ ∃ j ≤ q, ∃ k ≤ q,
      1/((q:ℝ)+1) ≤ deficitAt ν (k+1) (v+j)}
  have he (q : ℕ) : Rare S a (E q) := by
    obtain ⟨d,ε,hε,hg⟩ := Row.Segment.gap q
    refine (h ((2:ℝ)^((1+α)*d+(1+α))) (by positivity) ε hε).shift (d := d) ha ?_
    rintro v ⟨hv,j,hj,k,hk,ht⟩
    exact ⟨record_regular (β := critical) (p := 1+α) (by positivity) hv d,hg v j k hj hk ht⟩
  obtain ⟨Q,hQ,hq⟩ := avoid E he
  refine ⟨fun v => IsRecord χ (1+α) v ∧ Q v,fun _ hv => hv.1,?_,hQ.sub ?_⟩
  · intro j k hk ε hε
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨q,hj,hk,ht⟩ := ((eventually_ge_atTop j).and ((eventually_ge_atTop k).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε))).exists
    filter_upwards [hq q] with v hv h'
    exact lt_of_not_ge fun hf => hv h'.2 ⟨h'.1,j,hj,k,hk,ht.trans hf⟩
  rintro v ⟨hv,hv'⟩
  exact fun h => hv' ⟨hv,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan
