module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence.Comparison

/-! The interior mass is needed only on the sequence carrying
a flat contact limit. The annulus is chosen after the sequence.
The marked tests and the separated mass are compared on a common
subsequence, with the free graph size tending to infinity first. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence

open Filter NonGaussian
open IntegerCharge.Growth.History (State)
open Scaling.Record.Contact hiding InteriorMass bridge_of_gap exclude_flat bounds
open Scaling.Record.Axis (volumeWeight weight_pos)

variable {ν : State} {V : Annulus} {B : ℕ} {p A K d ε : ℝ}
variable {M U : ℝ} {u : ℕ → ℕ}

@[expose] def InteriorMass (ν : State) (V : Annulus) (d : ℝ) (u : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ᶠ N in atTop, d ≤ mass ν V (u n) N

theorem bridge_of_gap (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) (hε : 0 < ε)
    (hg : ∀ᶠ n in atTop, ε ≤ Charge.gap ν (2^(u n)))
    (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K) :
    ∃ (V : Annulus) (d : ℝ), 20 ≤ V.a * 2^V.L ∧ 0 < d ∧
      InteriorMass ν V d u ∧ Retain ν V B K := by
  obtain ⟨V,d,hm,hd,hr,hc⟩ := pointwise hν hB hK hh hε
  refine ⟨V,d,hm,hd,?_,hr⟩
  filter_upwards [hu.eventually (eventually_ge_atTop V.L),hg] with n hn he
  exact (hc (u n) hn he).frequently

theorem exclude_flat (hν : IsFreeBoundaryState betaChi ν)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 < K) (hU : 0 < U) (hd : 0 < d)
    (hr : Retain ν V B K) (ho : ∀ j ≥ V.L, ∀ᶠ N in atTop, Occupation ν V U N j)
    (hc : InteriorMass ν V d u) (hu : Tendsto u atTop atTop)
    (hM : 0 < M) (hf : Flat ν u M) (ht : Late ν V u) (hq : Saving ν V u) : False := by
  have hp := constant_pos V hU.le hK
  obtain ⟨ε,he,he'⟩ := exists_between (show 0 < d/2 / (constant V U K * M) by positivity)
  have hs : constant V U K * ε * M < d/2 := by
    rw [mul_right_comm]
    exact (lt_div_iff₀' (by positivity)).mp he'
  obtain ⟨m,hb⟩ := eventually_atTop.mp (small_mass hν hm hK hU hr ho hu hf ht hq he)
  have hx := single hν hm hK.le hU.le hr ho
  obtain ⟨k,hk,w,hw,hw'⟩ := select hν hd hu hc (m := max m V.L)
    (D := factor V (K * 21^3 * U) * M)
    (fun l hl => score_bound hν hx hu hf l (le_of_max_le_right hl))
  obtain ⟨l,hl,h⟩ := hb k (le_of_max_le_left hk)
  obtain ⟨n,hn,hn'⟩ := ((hw' l hl).and (hw.tendsto_atTop.eventually h)).exists
  obtain ⟨N,hN,hN'⟩ := (hn.and_eventually hn').exists
  exact hs.not_ge (hN.trans hN')

/-- A deficit bound only along flat contact sequences suffices. -/
theorem bounds (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (hgap : ∀ u H, 0 < H → Flat ν u H → Concentrated ν u →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ Charge.gap ν (2^(u n)))
    (ht : ∀ V : Annulus, 20 ≤ V.a * 2^V.L →
      ∀ u H, 0 < H → Flat ν u H → Concentrated ν u → Late ν V u ∧ Saving ν V u) :
    Bounds ν := by
  apply (bounds_iff hν).mpr
  rintro ⟨v,hv⟩
  obtain ⟨u,hf,h⟩ := flat_contact hν hM hw (hv.failure hν)
  have hH := mul_pos two_pos hM
  obtain ⟨ε,he,hg'⟩ := hgap u (2*M) hH hf h
  have hu := h.increasing.tendsto_atTop
  obtain ⟨V,d,hm,hd,hc,hr⟩ := bridge_of_gap hν hu he hg' hB hK hh
  obtain ⟨U,hU,ho⟩ := occupation hν hp hA hg hm
  obtain ⟨hl,hq⟩ := ht V hm u (2*M) hH hf h
  exact exclude_flat hν hm hK hU hd hr ho hc hu hH hf hl hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence
