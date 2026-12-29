module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Tail
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Moving
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial finite reading is small if the entire group is outside
the early shells. With the adjacent-window tail this gives a bound on
each coefficient of the actual grouped covariance. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation (covariance moved moved_close moved_moderate moved_supported)
open Meet.Restart.Layer (shiftMap)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open Filter
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A}
    {hk : K.push q = q} {e : Estimates hk}
    {ι : Type*} [DecidableEq ι] {h : Row ι hk}

private theorem finite_far_small (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (K₀ : ℕ) {I : Type*} (J : List I) (f : regular hk) (g : I → regular hk) (d : ι →₀ ℕ)
    (x : ℕ → I → Site)
    (hx : ∀ᶠ n in atTop, ∀ i ∈ J, (threshold r K₀ d.degree n : ℝ) < ‖x n i‖) :
    Small (fun n => finiteCovariance e h₀ n f (grouped e hh J g (x n)) d) := by
  let k := slotCount K₀ d.degree
  let g' (i) := moved hk hh (fun n => x n i) (g i)
  let g₀ (i) (n : ℕ) := shiftMap hk hh (x n i) (crop hk (Geometry.scale k n) (g i))
  let F := center hk k f
  let G (n : ℕ) := product e (J.map fun i => g₀ i n)
  let u (n : ℕ) := grouped e hh J g (x n)
  have hg' (i : I) : Moderate (g' i) := moved_moderate hk hh (fun n => x n i) (g i)
  have hclose (i : I) : Close (g' i) (g₀ i) := by
    obtain ⟨D,hD⟩ := Geometry.positive k
    exact (moved_close hk hh (fun n => x n i) (g i) (.of_forall hD)).symm
  have hu : Moderate u := product_moderate e J g' (fun i _ => hg' i)
  have hc : Close u G := product_close J g' g₀ (fun i _ => hg' i) (fun i _ => hclose i)
  have hG : Moderate G := hc.symm.moderate hu
  have hW (i) (hi : i ∈ earlySlots K₀ d.degree) : Away i G := by
    filter_upwards [hx] with n hn
    apply product_shell
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    obtain ⟨N,hN⟩ := group_far hi (hn j hj)
    exact ⟨N,(moved_supported hk hh (x n j) _ (g j)).mono hN⟩
  have hn (n : ℕ) : n ≤ id n ∧ id n ≤ n+1 := ⟨le_rfl,Nat.le_succ _⟩
  let s := Stage.plain ι hk id hn
  have hs := Variation.outside s he hh h₀ (d := d) (earlySlots_card K₀ d.degree)
    (fun _ => earlySlots_early) ((center_close hk k f).moderate (Moderate.const f))
    (fun i _ => center_inside hk i f) hG hW
  have ht := Variation.trim s hh e h₀ k (Moderate.const f) hu (center_close hk k f).symm hc d
  rw [Stage.plain_eq e h₀ _ hn] at ht
  unfold Close at ht
  have hsum := ht.add hs
  rw [sub_add_cancel,show s.window = cubes.box from rfl] at hsum
  change Small (fun n => finiteCovariance e h₀ n f (grouped e hh J g (x n)) d) at hsum
  exact hsum

theorem finite_far_uniform (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (K₀ : ℕ) {I : Type*} (J : List I) (f : regular hk) (g : I → regular hk) (d : ι →₀ ℕ)
    (m p w : ℕ) (hp : 2 ≤ p) :
    ∀ᶠ n in atTop, ∀ x : I → Site, (∀ i ∈ J, (threshold r K₀ d.degree n : ℝ) < ‖x i‖) →
      Orbit.weight w n * Moment.size hk m p
        (finiteCovariance e h₀ n f (grouped e hh J g x) d).val ≤ 4*2^m := by
  let P (n : ℕ) (x : I → Site) := ∀ i ∈ J, (threshold r K₀ d.degree n : ℝ) < ‖x i‖
  let B (n : ℕ) (x : I → Site) := finiteCovariance e h₀ n f (grouped e hh J g x) d
  have hP (n : ℕ) : ∃ x, P n x := by
    let t := threshold r K₀ d.degree n
    let y : Site := fun _ => (t:ℤ)+1
    have hy : ‖y 0‖ = (t:ℝ)+1 := by
      change ‖(t:ℤ)+1‖ = (t:ℝ)+1
      rw [Int.norm_eq_abs,abs_of_nonneg (by positivity)]
      push_cast
      rfl
    have hz : (t:ℝ) < ‖y 0‖ := by rw [hy]; linarith
    exact ⟨fun _ => y,fun _ _ => hz.trans_le (norm_le_pi_norm y 0)⟩
  have hsmall : ∀ᶠ n in atTop, ∀ x, P n x →
      Orbit.weight (w+(m+1)) n * moment p (B n x) ≤ 1 := by
    refine eventually_uniform hP fun x hx => ?_
    exact ((finite_far_small he hh h₀ K₀ J f g d x (.of_forall hx)) p hp
      (w+(m+1))).tendsto_atTop_zero.eventually_le_const zero_lt_one
  filter_upwards [hsmall] with n hn x hx
  have hsup : Supported (cubes.box (n+1)) (B n x) :=
    (finite_supported (e := e) h₀ n f (grouped e hh J g x) d).mono
      (cubes.increase (Nat.le_succ _))
  change Orbit.weight w n * Moment.size hk m p (B n x).val ≤ _
  refine (mul_le_mul_of_nonneg_left (Variation.local_size hp hsup)
    (zero_le_one.trans (weight_one ..))).trans ?_
  calc
    _ = (4*2^m) * (Orbit.weight (w+(m+1)) n * moment p (B n x)) := by
      unfold Orbit.weight
      rw [pow_add]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hn x hx) (by positivity)).trans_eq (mul_one _)

theorem actual_far (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    (hT : LocalTest.Approaches (finiteWeights e h h₀) cubes.box T)
    (K₀ : ℕ) {I : Type*} (J : List I) (f : regular hk) (g : I → regular hk) (d : ι →₀ ℕ)
    (m p w : ℕ) (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ x : I → Site,
      (∀ i ∈ J, ∀ j ∈ J, ‖x i‖ ≤ (K₀:ℝ)*‖x j‖) →
      (∀ i ∈ J, (threshold r K₀ d.degree n : ℝ) < ‖x i‖) →
      Moment.size hk m p (covariance T f (grouped e hh J g x) d).val ≤
        C * (Orbit.weight w n)⁻¹ := by
  obtain ⟨C,hC,ht⟩ := actual_tail he hh h₀ hT K₀ J f g d m p w hp
  refine ⟨C+4*2^m,by positivity,?_⟩
  filter_upwards [ht,finite_far_uniform he hh h₀ K₀ J f g d m p w hp] with n hn hj x hx hx'
  let Y := covariance T f (grouped e hh J g x) d
  let V := finiteCovariance e h₀ n f (grouped e hh J g x) d
  have h₁ : Moment.size hk m p (Y-V).val ≤ C * (Orbit.weight w n)⁻¹ := hn x hx
  have h₂ : Moment.size hk m p V.val ≤ (4*2^m)*(Orbit.weight w n)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (zero_lt_one.trans_le (weight_one ..)),mul_comm]
    exact hj x hx'
  calc
    _ = Moment.size hk m p ((Y-V)+V).val := by rw [sub_add_cancel]
    _ ≤ _ := ((Variation.size_add m hp (Y-V) V).trans (add_le_add h₁ h₂)).trans_eq
      (add_mul _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
