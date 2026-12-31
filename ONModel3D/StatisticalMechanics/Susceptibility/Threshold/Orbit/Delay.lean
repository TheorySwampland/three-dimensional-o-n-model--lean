module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Centre
import Mathlib.Tactic.Linarith

/-! In the order of limits used along a cluster orbit the angular table
can be compared on arbitrarily long fixed translates. Pay one transport
step per full interval of length `D`, and use the lower slope bound only
on the last interval. The time beyond which the comparison applies can
depend on the length. The error does not depend on it. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter Set
open QuantumFieldTheory.SpinField.Planar.Scaling.Equator

variable {M : ℕ → ℝ → ℝ} {T L w e : ℕ → ℝ} {D ε : ℝ}

/-- Uniform comparison on each *fixed* bounded interval of offsets. -/
@[expose] def OrderedUpTo (x : ℕ → ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ a b : ℝ, ∀ᶠ i in atTop, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → x i u ≤ x i v + ε

private theorem delayed (hD : 0 < D) (ht : Window.Transport M T w D)
    (hs : Tables M T L e) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ a b : ℝ, ∀ t : ℝ, T (k + ⌊(b-a)/D⌋₊) ≤ t+a →
      ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → M k (t+u) ≤ M k (t+v) + ε := by
  obtain ⟨F,hF⟩ := summable_iff_vanishing_norm.mp ht.cost _ (half_pos hε)
  obtain ⟨N,hN⟩ := F.exists_nat_subset_range
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hs.slope.and ((hs.large.eventually_ge_atTop D).and
    (hs.small.eventually_lt_const (half_pos hε))))
  filter_upwards [ht.chain,eventually_ge_atTop K,eventually_ge_atTop N] with k hc hk hn
  intro a b t htime u v hu huv hv
  let n := ⌊(v-u)/D⌋₊
  let l := k + n
  have hkl : k ≤ l := Nat.le_add_right ..
  have hn₁ : D * ((l:ℝ) - k) ≤ v-u := by
    simp only [l,Nat.cast_add,add_sub_cancel_left]
    exact (le_div_iff₀' hD).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr huv) hD.le))
  have hn₂ : v-u < D * ((l:ℝ) - k) + D := by
    have h := (div_lt_iff₀' hD).mp (Nat.lt_floor_add_one ((v-u)/D))
    simpa only [l,n,Nat.cast_add,add_sub_cancel_left,mul_add,mul_one] using h
  have hTl : T l ≤ t+u :=
    (ht.threshold (Nat.add_le_add_left (Nat.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub hv hu) hD.le)) k)).trans (htime.trans (by gcongr))
  have hshift := mul_nonneg hD.le (sub_nonneg.mpr (Nat.cast_le.mpr hkl : (k:ℝ) ≤ l))
  have htime' : T l ≤ t+u+D*((l:ℝ)-k) := hTl.trans (le_add_of_nonneg_right hshift)
  have hs' : t+u+D*((l:ℝ)-k) ≤ t+v := by linarith only [hn₁]
  have hleft := (hc k l le_rfl hkl _ hTl).2
  have hright := (hc k l le_rfl hkl (t+v) (htime'.trans hs')).1
  obtain ⟨hslope,hL,hsmall⟩ := hK l (hk.trans hkl)
  have hstep := (hslope _ _ htime' hs').loss (left_mem_Icc.mpr hs') (right_mem_Icc.mpr hs') hs'
  have hcost := hF (Finset.Ico k l) (Finset.disjoint_left.mpr fun j hj hjF =>
    (Finset.mem_range.mp (hN hjF)).not_ge (hn.trans (Finset.mem_Ico.mp hj).1))
  rw [Real.norm_eq_abs] at hcost
  rcases le_total (e l) 0 with he|he
  · have hdrop := mul_nonpos_of_nonpos_of_nonneg he (sub_nonneg.mpr hs')
    linarith only [hleft,hright,hstep,hdrop,(abs_lt.mp hcost).2,hε]
  · have hdrop := mul_le_mul_of_nonneg_left
      (show t+v-(t+u+D*((l:ℝ)-k)) ≤ L l by linarith only [hn₂,hL]) he
    linarith only [hleft,hright,hstep,hdrop,hsmall,(abs_lt.mp hcost).2]

theorem ordered_offsets (hD : 0 < D) (ht : Window.Transport M T w D)
    (hs : Tables M T L e) {t : ℕ → ℝ} (htime : Tendsto t atTop atTop) (hε : 0 < ε) :
    ∀ᶠ k in atTop, OrderedUpTo (fun i u => M k (t i + u)) ε := by
  filter_upwards [delayed hD ht hs hε] with k hk
  intro a b
  filter_upwards [(tendsto_atTop_add_const_right atTop a htime).eventually_ge_atTop
    (T (k + ⌊(b-a)/D⌋₊))] with i hi
  exact hk a b _ hi

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
