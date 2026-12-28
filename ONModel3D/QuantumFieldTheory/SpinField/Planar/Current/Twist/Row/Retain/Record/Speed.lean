module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Scope
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Fast
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Ratio

/-! A previous record before the entire test window controls every
increment of the saved loss in it. Its distance from the current
record need not be bounded. The resulting constant is independent of
the depth of the window. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Record

open Filter NonGaussian Budget Threshold Qualification
open Critical (pointDecayConstant pointDecayConstant_pos)
open NonGaussian.Long.Profile (Selected Quiet Scope)
open NonGaussian.Long.Layer (Fast unit unit_pos)
open NonGaussian.Relative (duration duration_pos)
open IntegerCharge.Growth IntegerCharge.Growth.History

structure Prepared (ν : State) (α : ℝ) (P : ℕ → Prop) : Prop where
  selected : ∀ v, P v → Selected ν α v
  quiet : Quiet ν P
  previous : ∃ C > (0:ℝ), ∀ k : ℕ, ∀ᶠ v : ℕ in atTop, P v →
    ∃ i : ℕ, i+k ≤ v ∧ Selected ν α i ∧
      amplitude ν (2^i) / axial ν (2^i) ≤ C * (amplitude ν (2^v) / axial ν (2^v))

variable {ν : State} {α ε ρ : ℝ} {P : ℕ → Prop}

private theorem ratio {a b d e g h A C B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (hh : 0 < h) (hA : 0 < A) (hC : 0 < C)
    (h₁ : A*d ≤ g) (h₂ : h ≤ B*e) (h₃ : b/h ≤ C*(a/g)) :
    d/a ≤ C*B/A * (e/b) := by
  rw [← mul_div_assoc,div_le_div_iff₀ hh hg] at h₃
  rw [div_mul_div_comm,div_le_div_iff₀ ha (mul_pos hA hb)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hb.le,h₃,
    mul_le_mul_of_nonneg_left h₂ (mul_pos hC ha).le]

theorem Prepared.window (h : Prepared ν α P) (hν : IsFreeBoundaryState betaChi ν)
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hr : ρ < 3) (hg : 3-α < ρ) :
    ∃ L : ℝ, ∀ k : ℕ, ∀ᶠ v : ℕ in atTop, P v → ∀ t ≤ k,
      saved ν ρ v - saved ν ρ (v-t) ≤ L := by
  obtain ⟨C,hC,hp⟩ := h.previous
  obtain ⟨A,hA,ha⟩ := lower_at_record hν (show 0 < 1+α by positivity) 1
  obtain ⟨K,_,hc⟩ := History.compare hν (p := 1+α) (by linarith only [hα]) hρ hr
    (by linarith only [hg])
  let B := pointDecayConstant
  have hB : 0 < B := pointDecayConstant_pos
  refine ⟨2*K + Real.logb 2 (C*B/A),fun k => ?_⟩
  filter_upwards [hp k] with v hv hv' t ht
  obtain ⟨i,hi,hsel,hi'⟩ := hv hv'
  have hs := h.selected v hv'
  have hu := ha v hs
  rw [one_mul] at hu
  have hx : axial ν (2^i) ≤ B * boxDensity ν (2^i) :=
    Bridge.Chain.Adaptive.axial_density hν i
  have he := ratio (amplitude_pos hν _) (amplitude_pos hν _) (axial_pos hν _)
    (axial_pos hν _) hA hC hu hx hi'
  have hd (n : ℕ) := boxDensity_pos hν (by positivity : 0 < (2:ℕ)^n)
  have hz := Real.logb_le_logb_of_le one_lt_two
    (div_pos (hd v) (amplitude_pos hν _)) he
  have hl (n : ℕ) : Real.logb 2 (boxDensity ν (2^n)) = density ν n := log_density hν n
  have hw (n : ℕ) : Real.logb 2 (amplitude ν (2^n)) = charge ν n := rfl
  rw [Real.logb_mul (by positivity) (div_pos (hd i) (amplitude_pos hν _)).ne',
    Real.logb_div (hd i).ne' (amplitude_pos hν _).ne',
    Real.logb_div (hd v).ne' (amplitude_pos hν _).ne',hl,hl,hw,hw] at hz
  have hm : saved ν ρ i ≤ saved ν ρ (v-t) := peak_mono _ (by omega)
  linarith only [hm,hz,(abs_le.mp (hc i hsel)).1,(abs_le.mp (hc v hs)).2]

theorem Prepared.fast (h : Prepared ν α P) (hν : IsFreeBoundaryState betaChi ν)
    (hα : 0 < α) (hα' : α < 1/8) (he : 0 < ε) :
    ∃ ρ U : ℝ, 5/2-α < ρ ∧ ρ < 3 ∧ 0 < U ∧
      ∀ k : ℕ, ∀ᶠ v : ℕ in atTop, P v → Fast ν ρ U ε k v := by
  let d := min (α/2) (ε/8)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdα : d ≤ α/2 := min_le_left ..
  have hdε : d ≤ ε/8 := min_le_right ..
  have hd' : d ≤ 1 := by linarith only [hdα, hα']
  have hr : 0 ≤ 3-d := by linarith only [hd']
  have hr' : 3-d < 3 := by linarith only [hd]
  have hp : 1 < 1+α := by linarith only [hα]
  obtain ⟨C,_,hc⟩ := History.compare hν hp hr hr' (by linarith only [hdα, hα])
  obtain ⟨D,_,hs⟩ := saved_le hν hr hr'
  let K := Real.logb 2 Critical.slidingConstant
  have hb : Monotone (mass ν) ∧ Budget.Growth (mass ν) K := dyadic_bounds (state_of_free hν)
  obtain ⟨L,hw⟩ := h.window hν hα hr hr' (by linarith only [hdα,hα])
  refine ⟨3-d, (2:ℝ)^(C+D+d*K+L), by linarith only [hdα,hα], hr', by positivity, fun k => ?_⟩
  filter_upwards [hw k,eventually_ge_atTop k] with v hv' hkv hP t ht
  have hsel := h.selected v hP
  have hv : IsRecord (mass ν) (1+α) v := hsel
  have hm := Nat.sub_le v t
  have hu := inner_density hb.1 hb.2 hd.le hd' (hv.of_le hp.le) hm
  have hi := hs (v-t)
  rw [loss] at hi
  have hl : d*((v:ℝ) - ↑(v-t)) ≤ ε*k := by
    rw [Nat.cast_sub (ht.trans hkv), sub_sub_cancel]
    exact mul_le_mul (by linarith only [hdε, he]) (Nat.cast_le.mpr ht) (by positivity) he.le
  apply (Real.logb_le_logb one_lt_two (duration_pos hν _ _)
    (mul_pos (by positivity) (unit_pos hν _ _))).mp
  rw [Real.logb_mul (by positivity) (unit_pos hν _ _).ne', ← sub_le_iff_le_add,
    clock_difference hν, Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
  linarith only [hu, hi, hl, hv' hP t ht, (abs_le.mp (hc v hv)).1]

theorem Prepared.scope (h : Prepared ν α P) (hν : IsFreeBoundaryState betaChi ν)
    (hα : 0 < α) (hα' : α < 1/8) : Scope ν α P := by
  obtain ⟨r,U,hr,hr',hU,ht⟩ := h.fast hν hα hα' (half_pos hα)
  have hp : 0 ≤ 3-α/2 := by linarith only [hα']
  have hp' : 3-α/2 < 3 := by linarith only [hα]
  obtain ⟨C,hC,hreg⟩ := History.regular hν (p := 1+α)
    (by linarith only [hα]) hp hp' (by linarith only [hα])
  refine ⟨h.selected,?_,⟨3-α/2,hp,hp',C,zero_lt_one.trans_le hC,
    Eventually.of_forall fun v hv => hreg v (h.selected v hv)⟩,h.quiet⟩
  obtain ⟨A,hA,ha⟩ := axial_lower hν
  refine ⟨r,max (pointDecayConstant/A) U,hr,hr',hU.trans_le (le_max_right ..),fun k => ?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 3,
    (eventually_all_finset (Finset.Iic k)).mpr fun j _ => ht j] with v hk h₃ hfast hP j hj
  have sel := h.selected v hP
  have hjv := hj.trans hk
  refine ⟨hjv,(sel.magnetic hν hα.le hjv hA (ha v h₃ (sel.weak hα.le))).trans ?_,
    (sel.smoothed hν hjv hU (hfast j (Finset.mem_Iic.mpr hj) hP)).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
      (by positivity)) (axial_pos hν _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
    (by positivity)) (amplitude_pos hν _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Record
