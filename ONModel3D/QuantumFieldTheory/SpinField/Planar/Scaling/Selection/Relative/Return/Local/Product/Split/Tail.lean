module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sum
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summability for every moving configuration gives a bound uniform
over configurations at each observation radius. Summing the resulting
majorant transfers the finite covariance to the actual posterior. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation (covariance evaluation)
open Meet.Restart.Layer (shiftMap)
open Letter.Packet (Absolute)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open Filter Finset
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A}
    {hk : K.push q = q} {e : Estimates hk}
    {ι : Type*} [DecidableEq ι] {h : Row ι hk}

private theorem eventually_uniform {X : Type*} {P Q : ℕ → X → Prop}
    (hP : ∀ n, ∃ x, P n x)
    (h : ∀ x : ℕ → X, (∀ n, P n (x n)) → ∀ᶠ n in atTop, Q n (x n)) :
    ∀ᶠ n in atTop, ∀ x, P n x → Q n x := by
  let x (n : ℕ) : X := if hbad : ∃ y, P n y ∧ ¬Q n y then hbad.choose else (hP n).choose
  have hx (n : ℕ) : P n (x n) := by
    by_cases hb : ∃ y, P n y ∧ ¬Q n y
    · rw [show x n = hb.choose from dite_eq_left hb]
      exact hb.choose_spec.1
    · rw [show x n = (hP n).choose from dite_eq_right hb]
      exact (hP n).choose_spec
  filter_upwards [h x hx] with n hn y hy
  by_contra hn'
  have hb : ∃ y, P n y ∧ ¬Q n y := ⟨y,hy,hn'⟩
  rw [show x n = hb.choose from dite_eq_left hb] at hn
  exact hb.choose_spec.2 hn

def grouped (e : Estimates hk) (hh : Homogeneous q) {I : Type*}
    (J : List I) (g : I → regular hk) (x : I → Site) : regular hk :=
  product e (J.map fun i => shiftMap hk hh (x i) (g i))

def finiteCovariance (e : Estimates hk) (h₀ : h 0 = 0) (n : ℕ) (f g : regular hk)
    (d : ι →₀ ℕ) : regular hk :=
  covariance (evaluation (finiteWeights e h h₀ n) (cubes.box n)) f g d

private theorem finite_supported (h₀ : h 0 = 0) (n : ℕ) (f g : regular hk) (d : ι →₀ ℕ) :
    Supported (cubes.box n) (finiteCovariance e h₀ n f g d) :=
  Variation.bracket_supported ..

theorem increment_uniform (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (K₀ : ℕ) {I : Type*} (J : List I) (f : regular hk) (g : I → regular hk) (d : ι →₀ ℕ)
    (m p w : ℕ) (hp : 2 ≤ p) :
    ∀ᶠ n in atTop, ∀ x : I → Site,
      (∀ i ∈ J, ∀ j ∈ J, ‖x i‖ ≤ (K₀:ℝ)*‖x j‖) →
      let G := grouped e hh J g x
      let Δ := finiteCovariance e h₀ (n+1) f G d - finiteCovariance e h₀ n f G d
      Orbit.weight w n * Moment.size hk m p Δ.val ≤ 4*2^m := by
  let P : ℕ → (I → Site) → Prop := fun _ x => ∀ i ∈ J, ∀ j ∈ J, ‖x i‖ ≤ (K₀:ℝ)*‖x j‖
  let D (n : ℕ) (x : I → Site) :=
    finiteCovariance e h₀ (n+1) f (grouped e hh J g x) d -
      finiteCovariance e h₀ n f (grouped e hh J g x) d
  have he' : ∀ᶠ n in atTop, ∀ x, P n x → Orbit.weight (w+(m+1)) n * moment p (D n x) ≤ 1 := by
    refine eventually_uniform (fun _ => ⟨fun _ => 0,by simp [P]⟩) fun x hx => ?_
    have hsmall := moved_group_increment he hh h₀ K₀ J (fun i n => x n i) hx f g d
    exact (hsmall p hp (w+(m+1))).tendsto_atTop_zero.eventually_le_const zero_lt_one
  filter_upwards [he'] with n hn x hx
  have hs₀ := finite_supported (e := e) h₀ n f (grouped e hh J g x) d
  have hs₁ := finite_supported (e := e) h₀ (n+1) f (grouped e hh J g x) d
  have hs : Supported (cubes.box (n+1)) (D n x) :=
    hs₁.sub (hs₀.mono (cubes.increase (Nat.le_succ _)))
  change Orbit.weight w n * Moment.size hk m p (D n x).val ≤ _
  refine (mul_le_mul_of_nonneg_left (Variation.local_size hp hs)
    (zero_le_one.trans (weight_one ..))).trans ?_
  calc
    _ = (4*2^m) * (Orbit.weight (w+(m+1)) n * moment p (D n x)) := by
      unfold Orbit.weight
      rw [pow_add]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hn x hx) (by positivity)).trans_eq (mul_one _)

private theorem weight_mono (w : ℕ) {n j : ℕ} (hn : n ≤ j) :
    Orbit.weight w n ≤ Orbit.weight w j :=
  pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn) w

private theorem unweight {n j w : ℕ} {C y : ℝ} (hn : n ≤ j) (hy : 0 ≤ y)
    (h : Orbit.weight (w+2) j * y ≤ C) :
    y ≤ (C*(Orbit.weight w n)⁻¹)*(Orbit.weight 2 j)⁻¹ := by
  have hw : 0 < Orbit.weight w n := zero_lt_one.trans_le (weight_one ..)
  have ha : 0 < Orbit.weight 2 j := zero_lt_one.trans_le (weight_one ..)
  calc
    y ≤ C/(Orbit.weight w n * Orbit.weight 2 j) := (le_div_iff₀ (mul_pos hw ha)).mpr (by
      calc
        _ = (Orbit.weight w n * Orbit.weight 2 j)*y := mul_comm _ _
        _ ≤ (Orbit.weight w j * Orbit.weight 2 j)*y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (weight_mono w hn) ha.le) hy
        _ ≤ _ := by
          rw [← show Orbit.weight (w+2) j = Orbit.weight w j * Orbit.weight 2 j from pow_add _ _ _]
          exact h)
    _ = _ := by rw [div_eq_mul_inv,mul_inv_rev]; ring

set_option maxHeartbeats 600000 in
theorem actual_tail (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    (hT : LocalTest.Approaches (finiteWeights e h h₀) cubes.box T)
    (K₀ : ℕ) {I : Type*} (J : List I) (f : regular hk) (g : I → regular hk) (d : ι →₀ ℕ)
    (m p w : ℕ) (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ x : I → Site,
      (∀ i ∈ J, ∀ j ∈ J, ‖x i‖ ≤ (K₀:ℝ)*‖x j‖) →
      let G := grouped e hh J g x
      Moment.size hk m p (covariance T f G d - finiteCovariance e h₀ n f G d).val ≤
        C * (Orbit.weight w n)⁻¹ := by
  let a (n : ℕ) := (Orbit.weight 2 n)⁻¹
  have ha : Summable a := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
    simpa only [a,Orbit.weight,Nat.cast_add,Nat.cast_one,one_div] using h
  have ha₀ n : 0 ≤ a n := inv_nonneg.mpr (zero_le_one.trans (weight_one ..))
  refine ⟨(4*2^m)*(∑' n,a n),mul_nonneg (by positivity) (tsum_nonneg ha₀),?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (increment_uniform he hh h₀ K₀ J f g d m p (w+2) hp)
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  let G := grouped e hh J g x
  let V (j : ℕ) := finiteCovariance e h₀ j f G d
  let u (j : ℕ) := V (j+n+1) - V (j+n)
  have hshift : Tendsto (fun j : ℕ => j+n) atTop atTop :=
    (tendsto_add_atTop_iff_nat n).mpr tendsto_id
  have hb (m' p' w' : ℕ) (hp' : 2 ≤ p') :
      ∀ᶠ j in atTop, Moment.size hk m' p' (u j).val ≤
        ((4*2^m')*(Orbit.weight w' n)⁻¹) * a (j+n) := by
    have ht := hshift.eventually
      (increment_uniform he hh h₀ K₀ J f g d m' p' (w'+2) hp')
    filter_upwards [ht] with j hj
    exact unweight (Nat.le_add_left n j) (Moment.size_nonneg ..) (hj x hx)
  have hmajor : Summable (fun j => a (j+n)) := (summable_nat_add_iff n).mpr ha
  have hu : Absolute u := by
    intro k s hs
    refine (hmajor.mul_left ((4*2^k)*(Orbit.weight 0 n)⁻¹)).of_norm_bounded_eventually_nat ?_
    filter_upwards [hb k s 0 hs] with j hj
    rwa [Real.norm_of_nonneg (Moment.size_nonneg ..)]
  have hv : Tendsto (fun j => (V (j+n)).val) atTop (𝓝 (covariance T f G d).val) := by
    have hc := Variation.bracket_limit he hh hT f G d
    have ht := hc.tends.add (tendsto_const_nhds (x := (covariance T f G d).val))
    simp only [sub_add_cancel,zero_add] at ht
    exact ht.comp hshift
  have htel (j : ℕ) : ∑ i ∈ range j, (u i).val = (V (j+n)).val - (V n).val := by
    change ∑ i ∈ range j, ((V (i+n+1)).val - (V (i+n)).val) = _
    simpa only [Nat.add_right_comm,Nat.zero_add] using sum_range_sub (fun i => (V (i+n)).val) j
  have hsum : (hu.total).val = (covariance T f G d - V n).val :=
    tendsto_nhds_unique hu.sum.tendsto_sum_nat
      ((hv.sub_const (V n).val).congr fun j => (htel j).symm)
  change Moment.size hk m p (covariance T f G d - V n).val ≤ _
  rw [← hsum]
  refine (hu.size_le m p hp).trans ?_
  have hb₁ (j : ℕ) : Moment.size hk m p (u j).val ≤
      ((4*2^m)*(Orbit.weight w n)⁻¹) * a (j+n) := by
    exact unweight (Nat.le_add_left n j) (Moment.size_nonneg ..)
      (hN (j+n) (hn.trans (Nat.le_add_left n j)) x hx)
  have hs : (∑' j, a (j+n)) ≤ ∑' j, a j := by
    rw [← ha.sum_add_tsum_nat_add n]
    exact le_add_of_nonneg_left (sum_nonneg fun j _ => ha₀ j)
  refine ((hu m p hp).tsum_le_tsum hb₁ (hmajor.mul_left ((4*2^m)*(Orbit.weight w n)⁻¹))).trans ?_
  rw [tsum_mul_left]
  have hw : 0 ≤ (Orbit.weight w n)⁻¹ := inv_nonneg.mpr (zero_le_one.trans (weight_one ..))
  exact (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by positivity : 0 ≤ (4:ℝ)*2^m) hw)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
