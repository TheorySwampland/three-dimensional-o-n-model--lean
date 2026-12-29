module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Reach
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.Linarith

/-! A fixed-lag comparison suffices to prevent either endpoint of a
visit from entering any fixed multiple of the logarithmic window.
The comparison is used only where the boundary error is negligible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Asymptotics Filter Real
open scoped Topology

/-- The constant is common to all fixed lags. The threshold may
depend on the lag and on the sequence of visits. -/
def Interior (l : Filter ℕ) (w : ℕ → ℝ) (P : ℕ → Prop) : Prop :=
  ∃ δ > (0:ℝ), ∃ K > (0:ℝ), ∀ k : ℕ, ∀ n : ℕ → ℕ, Tendsto n atTop l →
    ((fun i => exp (-δ * (reach P (n i):ℝ))) =o[atTop] (w ∘ n)) →
    ∀ᶠ i in atTop, ∀ y, Nat.dist (n i) y ≤ k → w (n i) ≤ K * w y

variable {w : ℕ → ℝ} {l : Filter ℕ} {P : ℕ → Prop}
    (hw : Meet.PositiveScale atTop w) (hp : ∀ i, 0 ≤ w i)
    (hnear : ∀ k : ℕ, ∃ A > (0:ℝ), ∀ᶠ n in atTop, ∀ y, Nat.dist n y ≤ k → w y ≤ A * w n)
    (hl : l ≤ atTop)
    (hmove : ∀ n m j : ℕ → ℕ, Tendsto n atTop l → Tendsto m atTop atTop →
      (∀ i, j i ≤ Nat.dist (n i) (m i)) →
      Tendsto (fun i => amount w (n i) (m i) (j i)) atTop (𝓝 0) →
      Tendsto (fun i => atStep (n i) (m i) (j i)) atTop l)

include hw hp hnear hl hmove

theorem Interior.short (h : Interior l w P) {C : ℝ} (hC : 0 < C) {n m : ℕ → ℕ}
    (hn : Tendsto n atTop l) (hm : Tendsto m atTop atTop)
    (hreach : ∀ i, Nat.dist (n i) (m i) ≤ reach P (n i))
    (hlen : ∀ᶠ i in atTop, (Nat.dist (n i) (m i) : ℝ) ≤ C * Meet.window w (n i)) :
    Tendsto (fun i => amount w (n i) (m i) (Nat.dist (n i) (m i))) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (amount_nonneg hp _ _ _),?_⟩
  intro ε hε
  by_contra! hfar
  obtain ⟨f,hf,he⟩ := exists_seq_forall_of_frequently hfar
  obtain ⟨δ,hd,K,hK,hfix⟩ := h
  obtain ⟨ρ,hρ,hlo⟩ := exists_between (lt_min (half_pos hd) (one_div_pos.mpr hC))
  have hd' : 2 * ρ ≤ δ := (lt_div_iff₀' two_pos).mp (lt_min_iff.mp hlo).1 |>.le
  have hc := (lt_div_iff₀ hC).mp (lt_min_iff.mp hlo).2
  obtain ⟨k,hk,hsmall⟩ := exists_lag hρ K
  choose j hj using fun i => crossing (he i) ρ
  let u := n ∘ f
  let v := m ∘ f
  let z := fun i => atStep (u i) (v i) (j i)
  have hu : Tendsto u atTop l := hn.comp hf
  have hu' := hu.mono_right hl
  have hv : Tendsto v atTop atTop := hm.comp hf
  have hz : Tendsto z atTop l := hmove u v j hu hv (fun i => (hj i).index)
    (Crossing.prefix_zero hj hp hw.zero hu' hv hε hρ)
  have hj' := Crossing.index_top hj hw hnear hu' hε hρ hc (hf.eventually hlen)
  have hr (i : ℕ) : Nat.dist (u i) (v i) ≤ j i + reach P (z i) := by
    have hb := (hreach (f i)).trans (reach_le P (u i) (z i))
    rwa [show Nat.dist (u i) (z i) = j i from distance (hj i).index] at hb
  have ht := hfix k z hz (Crossing.boundary hj hw.zero hu' hv hε hρ hd' hr)
  obtain ⟨i,hi,hi'⟩ := ((hj'.eventually_ge_atTop k).and ht).exists
  refine ((hj i).backward hp hε hK hk hi hsmall).not_ge (hi' _ ?_)
  exact (nearby (Nat.sub_le (j i) k) (hj i).index).trans_le (by omega)

/-- The window is asymptotically smaller than the distance to the
nearest failed cell, even on the side preceding the visit. -/
theorem Interior.room [l.IsCountablyGenerated] (h : Interior l w P)
    (hP : ∀ᶠ n in l, P n)
    (hsub : Meet.window w =o[atTop] fun n : ℕ => (n:ℝ)) :
    Meet.window w =o[l] fun n => (reach P n : ℝ) := by
  apply IsLittleO.of_bound
  intro c hc
  by_contra! hfar
  obtain ⟨n,hn,hbad⟩ := exists_seq_forall_of_frequently hfar
  have hn' := hn.mono_right hl
  choose m hm hb using fun i => reach_witness P (n i)
  have hlen : ∀ᶠ i in atTop, (Nat.dist (n i) (m i) : ℝ) ≤ c⁻¹ * Meet.window w (n i) := by
    filter_upwards [hn'.eventually hw.large] with i hi
    have hh := hbad i
    rw [Real.norm_of_nonneg (zero_le_one.trans hi),Real.norm_of_nonneg (Nat.cast_nonneg _)] at hh
    rw [hm,le_inv_mul_iff₀ hc]
    exact hh.le
  have hm' : Tendsto m atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [hn'.eventually_ge_atTop (2*a),hlen,
      hn'.eventually ((hsub.const_mul_left c⁻¹).bound (half_pos one_pos))] with i hi hi' hh
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hh
    have hd : (2:ℝ) * (Nat.dist (n i) (m i) : ℝ) ≤ n i := by
      linarith only [hi'.trans ((le_abs_self _).trans hh)]
    have he : 2 * Nat.dist (n i) (m i) ≤ n i := by exact_mod_cast hd
    have ht := Nat.dist_tri_left' (n i) (m i)
    omega
  have ht := h.short hw hp hnear hl hmove (inv_pos.mpr hc) hn hm' (fun i => (hm i).le) hlen
  have hm'' := hmove n m _ hn hm' (fun _ => le_rfl) ht
  simp only [finish] at hm''
  obtain ⟨i,hi,hi'⟩ := ((hm'.eventually_gt_atTop 0).and (hm''.eventually hP)).exists
  exact (hb i).elim hi.ne' (fun he => he hi')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
