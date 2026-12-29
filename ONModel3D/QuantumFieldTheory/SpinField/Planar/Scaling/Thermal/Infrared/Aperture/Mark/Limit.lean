module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Suppression
import Mathlib.Tactic.Positivity

/-! Every isolated crossing of two independent bridges is ruled out
by two one-bridge return estimates and one reverse comparison.
Both errors are measured in the units of the particular row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Record.Contact (Annulus clock constant constant_pos)
variable {b : ℕ → ℝ} {u : ℕ → ℕ} {V : Annulus}
    {K C A U c η H d ε : ℝ}

def Late (β : ℕ → Length.Band) (V : Annulus) (u : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, ∀ c H ε : ℝ, 0 < c → 0 < H → 0 < ε →
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      returns (β n) V N (u n) (c * 2^(u n-l)) (H * 2^(u n-p)) ≤
        ε * clock (XY.freeState (β n)) (u n)

def Saving (β : ℕ → Length.Band) (V : Annulus) (u : ℕ → ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ p : ℕ,
    ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      Reverse (β n) V N (u n) ((2:ℝ)^(u n-k)/4) ((2:ℝ)^(u n-p)) ε

private theorem consume (τ : Length.Band) {j k l r p : ℕ}
    (hkl : k+2 ≤ l) (hpl : p+3 ≤ l) (hlr : l+4 ≤ r) (hrv : V.L ≤ r) (hj : r ≤ j)
    (hm : 20 ≤ V.a * 2^V.L)
    (hK : 0 < K) (hh : Clock.Bound K)
    (hU : 0 < U) (ho : ∀ N, Occupation τ V U N j)
    (he : 0 < ε) (hw : (2:ℝ)^j * m τ ≤ 1)
    (hflat : weight τ j ≤ H * weight τ (j-r))
    (hr : ∀ᶠ N in atTop, Reverse τ V N j ((2:ℝ)^(j-k)/4) ((2:ℝ)^(j-p)) ε)
    (ha : ∀ᶠ N in atTop, returns τ V N j (6 * 2^(j-l)) ((1/2) * 2^(j-p)) ≤
      ε * clock (XY.freeState τ) j)
    (hb : ∀ᶠ N in atTop, returns τ V N j ((11+10) * 2^(j-r)) (1 * 2^(j-l)) ≤
      ε * clock (XY.freeState τ) j) :
    ∀ᶠ N in atTop, apart τ V j k l N ≤ constant V U K * ε * H := by
  have hij : j-r + V.L ≤ j := by omega
  filter_upwards [retain τ hK.le hh hm hij hw,hr,ha,hb] with N hr' hp' ha' hb'
  have hu := suppression_dyadic τ (B := 11) hm hK.le hU.le he.le
    hkl hpl hlr hrv hj (ho N) hr'
    (by simpa only [one_div,inv_mul_eq_div] using ha')
    (by simpa only [Nat.cast_ofNat,one_mul] using hb') hp'
  apply le_of_mul_le_mul_right _ (weight_pos (in_band τ.property).1 (j-r))
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left hflat (mul_pos (constant_pos V hU.le hK) he).le)

theorem small (h : Plateau b u H)
    (hm : 20 ≤ V.a * 2^V.L)
    (hK : 0 < K) (hh : Clock.Bound K)
    (hU : 0 < U) (ho : ∀ β : Length.Band, ∀ j ≥ V.L, (2:ℝ)^j * m β ≤ 1 →
      ∀ N, Occupation β V U N j)
    (ht : Late (row h) V u) (hq : Saving (row h) V u) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ l ≥ k+2, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      apart (row h n) V (u n) k l N ≤ constant V U K * ε * H := by
  filter_upwards [hq] with k hk'
  obtain ⟨p,hp'⟩ := hk' ε he
  obtain ⟨l,hl,ha⟩ := ((eventually_ge_atTop (max (k+2) (p+3))).and
    (ht p 6 (1/2) ε (by norm_num) (by norm_num) he)).exists
  obtain ⟨r,hrr,hb⟩ := ((eventually_ge_atTop (max (l+4) V.L)).and
    (ht l (11+10) 1 ε (by norm_num) one_pos he)).exists
  obtain ⟨hkl,hpl⟩ := max_le_iff.mp hl
  obtain ⟨hlr,hrv⟩ := max_le_iff.mp hrr
  refine ⟨l,hkl,?_⟩
  filter_upwards [h.large.eventually (eventually_ge_atTop r),h.short.eventually_le_const one_pos,
    h.flat r,hp',ha,hb] with n hj hw hflat hr ha' hb'
  exact consume (row h n) hkl hpl hlr hrv hj hm hK hh hU
    (ho (row h n) (u n) (hrv.trans hj) hw) he hw hflat hr ha' hb'

theorem exclude (h : Plateau b u H) (hH : 0 < H)
    (hm : 20 ≤ V.a * 2^V.L) (hd : 0 < d) (hi : Isolated h V d)
    (hK : 0 < K) (hh : Clock.Bound K)
    (hU : 0 < U) (ho : ∀ β : Length.Band, ∀ j ≥ V.L, (2:ℝ)^j * m β ≤ 1 →
      ∀ N, Occupation β V U N j)
    (ht : Late (row h) V u) (hq : Saving (row h) V u) : False := by
  have hp := constant_pos V hU.le hK
  obtain ⟨ε,he,he'⟩ := exists_between (show 0 < d/2 / (constant V U K * H) by positivity)
  have hs : constant V U K * ε * H < d/2 := by
    rw [mul_right_comm]
    exact (lt_div_iff₀' (by positivity)).mp he'
  unfold Isolated at hi
  obtain ⟨k,hk,l,hkl,hl⟩ := (hi.and_eventually (small h hm hK hh hU ho ht hq he)).exists
  obtain ⟨n,hn,hn'⟩ := ((hk l hkl).and_eventually hl).exists
  obtain ⟨N,hN,hN'⟩ := (hn.and_eventually hn').exists
  exact hs.not_ge (hN.trans hN')

def Tests : Prop :=
  ∀ b u H, 0 < H → ∀ h : Plateau b u H, ∀ V : Annulus, 20 ≤ V.a * 2^V.L →
    Late (row h) V u ∧ Saving (row h) V u

theorem no_flat {L : ℕ} (ht : Current.BoundedTwist)
    (hd : Density 1 c) (hc : 0 < c) (hL : 4 ≤ L) (hK : 0 ≤ K)
    (hr : Newton.Contact.Roots 1 K L)
    (hs : Length.Return.Powers 1 η C) (hη : 0 < η) (hη' : η ≤ 1/4) (hC : 0 < C)
    (hx : Tests) : NoFlat := by
  intro b u H hH h
  obtain ⟨V,d,hm,hd',hi⟩ := h.isolated ht zero_lt_one hd hc hL hK hr hs hη hC
  have hg : Reheat.Growth η C⁻¹ C := by
    intro β hb r t hr hrt hmt
    obtain ⟨hl,hu,_⟩ := hs β hb r t hr hrt hmt
    have hp := positive (in_band hb) r
    exact ⟨(le_div_iff₀ hp).mp hl,(div_le_iff₀ hp).mp hu⟩
  obtain ⟨M,hM,hh⟩ := Clock.bound hL hK hr hd hc hg (inv_pos.mpr hC) hη hη'
  obtain ⟨B,hB,ho⟩ := occupation hd hc hg (inv_pos.mpr hC) hη hη' hm
  obtain ⟨hl,hq⟩ := hx b u H hH h V hm
  exact exclude h hH hm hd' hi hM hh hB ho hl hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
