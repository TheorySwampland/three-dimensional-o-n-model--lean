module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Uniform.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniformity over bounded sets of input tests passes through
the finite-window comparison and the actual posterior limit. -/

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

private structure Sample (I : Type*) (J : List I) (B : Set (regular hk)) where
  nearTest : regular hk
  farTest : I → regular hk
  position : I → Site
  near_mem : nearTest ∈ B
  far_mem : ∀ i ∈ J, farTest i ∈ B

private theorem weighted_size (n m p w : ℕ) (hp : 2 ≤ p) {u : regular hk}
    (hs : Supported (cubes.box (n+1)) u)
    (hu : Orbit.weight (w+(m+1)) n * moment p u ≤ 1) :
    Orbit.weight w n * Moment.size hk m p u.val ≤ 4*2^m := by
  refine (mul_le_mul_of_nonneg_left (Variation.local_size hp hs)
    (zero_le_one.trans (weight_one ..))).trans ?_
  calc
    _ = (4*2^m) * (Orbit.weight (w+(m+1)) n * moment p u) := by
      unfold Orbit.weight
      rw [pow_add]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (mul_one _)

theorem increment_uniform_bounded (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (K₀ : ℕ) {I : Type*} (J : List I) {B : Set (regular hk)} (hB : MomentBounded B)
    (hne : B.Nonempty) (d : ι →₀ ℕ) (m p w : ℕ) (hp : 2 ≤ p) :
    ∀ᶠ n in atTop, ∀ f ∈ B, ∀ (g : I → regular hk), (∀ i ∈ J, g i ∈ B) →
      ∀ x : I → Site, (∀ i ∈ J, ∀ j ∈ J, ‖x i‖ ≤ (K₀:ℝ)*‖x j‖) →
      let G := grouped e hh J g x
      let Δ := finiteCovariance e h₀ (n+1) f G d - finiteCovariance e h₀ n f G d
      Orbit.weight w n * Moment.size hk m p Δ.val ≤ 4*2^m := by
  let P (_ : ℕ) (z : Sample I J B) := ∀ i ∈ J, ∀ j ∈ J,
    ‖z.position i‖ ≤ (K₀:ℝ)*‖z.position j‖
  let D (n : ℕ) (z : Sample I J B) :=
    finiteCovariance e h₀ (n+1) z.nearTest (grouped e hh J z.farTest z.position) d -
      finiteCovariance e h₀ n z.nearTest (grouped e hh J z.farTest z.position) d
  obtain ⟨z,hz⟩ := hne
  have hP (n : ℕ) : ∃ z, P n z := ⟨⟨z,fun _ => z,fun _ => 0,hz,fun _ _ => hz⟩,by simp [P]⟩
  have ht : ∀ᶠ n in atTop, ∀ z, P n z → Orbit.weight (w+(m+1)) n * moment p (D n z) ≤ 1 := by
    refine eventually_uniform hP fun z hz' => ?_
    have hs := moved_group_increment_bounded he hh h₀ K₀ J
      (fun i n => (z n).position i) hz' hB (fun n => (z n).nearTest) (fun i n => (z n).farTest i)
      d (fun n => (z n).near_mem) (fun i hi n => (z n).far_mem i hi)
    exact (hs p hp (w+(m+1))).tendsto_atTop_zero.eventually_le_const zero_lt_one
  filter_upwards [ht] with n hn f hf g hg x hx
  have hs₀ := finite_supported (e := e) h₀ n f (grouped e hh J g x) d
  have hs₁ := finite_supported (e := e) h₀ (n+1) f (grouped e hh J g x) d
  exact weighted_size n m p w hp (hs₁.sub (hs₀.mono (cubes.increase (Nat.le_succ _))))
    (hn ⟨f,g,x,hf,hg⟩ hx)

theorem finite_far_uniform_bounded (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (K₀ : ℕ) {I : Type*} (J : List I) {B : Set (regular hk)} (hB : MomentBounded B)
    (hne : B.Nonempty) (d : ι →₀ ℕ) (m p w : ℕ) (hp : 2 ≤ p) :
    ∀ᶠ n in atTop, ∀ f ∈ B, ∀ (g : I → regular hk), (∀ i ∈ J, g i ∈ B) →
      ∀ x : I → Site, (∀ i ∈ J, (threshold r K₀ d.degree n : ℝ) < ‖x i‖) →
      Orbit.weight w n * Moment.size hk m p
        (finiteCovariance e h₀ n f (grouped e hh J g x) d).val ≤ 4*2^m := by
  let P (n : ℕ) (z : Sample I J B) := ∀ i ∈ J, (threshold r K₀ d.degree n : ℝ) < ‖z.position i‖
  let D (n : ℕ) (z : Sample I J B) :=
    finiteCovariance e h₀ n z.nearTest (grouped e hh J z.farTest z.position) d
  obtain ⟨z,hz⟩ := hne
  have hP (n : ℕ) : ∃ z, P n z := by
    let t := threshold r K₀ d.degree n
    let y : Site := fun _ => (t:ℤ)+1
    have hy : ‖y 0‖ = (t:ℝ)+1 := by
      change ‖(t:ℤ)+1‖ = (t:ℝ)+1
      rw [Int.norm_eq_abs,abs_of_nonneg (by positivity)]
      push_cast
      rfl
    have h' : (t:ℝ) < ‖y 0‖ := by rw [hy]; linarith
    exact ⟨⟨z,fun _ => z,fun _ => y,hz,fun _ _ => hz⟩,fun _ _ => h'.trans_le (norm_le_pi_norm y 0)⟩
  have ht : ∀ᶠ n in atTop, ∀ z, P n z → Orbit.weight (w+(m+1)) n * moment p (D n z) ≤ 1 := by
    refine eventually_uniform hP fun z hz' => ?_
    have hs := finite_far_small_bounded he hh h₀ K₀ J hB (fun n => (z n).nearTest)
      (fun i n => (z n).farTest i) d (fun n => (z n).near_mem) (fun i hi n => (z n).far_mem i hi)
      (fun n => (z n).position) (.of_forall hz')
    exact (hs p hp (w+(m+1))).tendsto_atTop_zero.eventually_le_const zero_lt_one
  filter_upwards [ht] with n hn f hf g hg x hx
  have hs := finite_supported (e := e) h₀ n f (grouped e hh J g x) d
  exact weighted_size n m p w hp (hs.mono (cubes.increase (Nat.le_succ _)))
    (hn ⟨f,g,x,hf,hg⟩ hx)

set_option maxHeartbeats 600000 in
theorem actual_tail_bounded (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    (hT : LocalTest.Approaches (finiteWeights e h h₀) cubes.box T)
    (K₀ : ℕ) {I : Type*} (J : List I) {B : Set (regular hk)} (hB : MomentBounded B)
    (hne : B.Nonempty) (d : ι →₀ ℕ)
    (m p w : ℕ) (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ f ∈ B, ∀ (g : I → regular hk), (∀ i ∈ J, g i ∈ B) →
      ∀ x : I → Site, (∀ i ∈ J, ∀ j ∈ J, ‖x i‖ ≤ (K₀:ℝ)*‖x j‖) →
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
    (increment_uniform_bounded he hh h₀ K₀ J hB hne d m p (w+2) hp)
  filter_upwards [eventually_ge_atTop N] with n hn f hf g hg x hx
  let G := grouped e hh J g x
  let V (j : ℕ) := finiteCovariance e h₀ j f G d
  let u (j : ℕ) := V (j+n+1) - V (j+n)
  have hshift : Tendsto (fun j : ℕ => j+n) atTop atTop :=
    (tendsto_add_atTop_iff_nat n).mpr tendsto_id
  have hb (m' p' w' : ℕ) (hp' : 2 ≤ p') :
      ∀ᶠ j in atTop, Moment.size hk m' p' (u j).val ≤
        ((4*2^m')*(Orbit.weight w' n)⁻¹) * a (j+n) := by
    have ht := hshift.eventually
      (increment_uniform_bounded he hh h₀ K₀ J hB hne d m' p' (w'+2) hp')
    filter_upwards [ht] with j hj
    exact unweight (Nat.le_add_left n j) (Moment.size_nonneg ..) (hj f hf g hg x hx)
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
      (hN (j+n) (hn.trans (Nat.le_add_left n j)) f hf g hg x hx)
  have hs : (∑' j, a (j+n)) ≤ ∑' j, a j := by
    rw [← ha.sum_add_tsum_nat_add n]
    exact le_add_of_nonneg_left (sum_nonneg fun j _ => ha₀ j)
  refine ((hu m p hp).tsum_le_tsum hb₁ (hmajor.mul_left ((4*2^m)*(Orbit.weight w n)⁻¹))).trans ?_
  rw [tsum_mul_left]
  have hw : 0 ≤ (Orbit.weight w n)⁻¹ := inv_nonneg.mpr (zero_le_one.trans (weight_one ..))
  exact (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by positivity : 0 ≤ (4:ℝ)*2^m) hw)).trans_eq (by ring)

theorem actual_far_bounded (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    (hT : LocalTest.Approaches (finiteWeights e h h₀) cubes.box T)
    (K₀ : ℕ) {I : Type*} (J : List I) {B : Set (regular hk)} (hB : MomentBounded B)
    (hne : B.Nonempty) (d : ι →₀ ℕ)
    (m p w : ℕ) (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ f ∈ B, ∀ (g : I → regular hk), (∀ i ∈ J, g i ∈ B) →
      ∀ x : I → Site, (∀ i ∈ J, ∀ j ∈ J, ‖x i‖ ≤ (K₀:ℝ)*‖x j‖) →
      (∀ i ∈ J, (threshold r K₀ d.degree n : ℝ) < ‖x i‖) →
      Moment.size hk m p (covariance T f (grouped e hh J g x) d).val ≤
        C * (Orbit.weight w n)⁻¹ := by
  obtain ⟨C,hC,ht⟩ := actual_tail_bounded he hh h₀ hT K₀ J hB hne d m p w hp
  refine ⟨C+4*2^m,by positivity,?_⟩
  filter_upwards [ht,finite_far_uniform_bounded he hh h₀ K₀ J hB hne d m p w hp] with n hn hj f hf g hg x hx hx'
  let Y := covariance T f (grouped e hh J g x) d
  let V := finiteCovariance e h₀ n f (grouped e hh J g x) d
  have h₁ : Moment.size hk m p (Y-V).val ≤ C * (Orbit.weight w n)⁻¹ := hn f hf g hg x hx
  have h₂ : Moment.size hk m p V.val ≤ (4*2^m)*(Orbit.weight w n)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (zero_lt_one.trans_le (weight_one ..)),mul_comm]
    exact hj f hf g hg x hx'
  calc
    _ = Moment.size hk m p ((Y-V)+V).val := by rw [sub_add_cancel]
    _ ≤ _ := ((Variation.size_add m hp (Y-V) V).trans (add_le_add h₁ h₂)).trans_eq
      (add_mul _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
