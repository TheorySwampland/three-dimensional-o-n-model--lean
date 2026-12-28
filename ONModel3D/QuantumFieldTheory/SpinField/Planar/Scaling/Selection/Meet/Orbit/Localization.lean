module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Decay
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! The spatial tail for a local input pays for every polynomial
weight on the true posterior core. Its onset may be as late as a
constant times the volume of the input box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit

open Reference Filter Finset
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {r C : ℝ} {H : ℕ}

def weight (m n : ℕ) := (n+1:ℝ)^m

theorem weight_one (m n : ℕ) : 1 ≤ weight m n :=
  one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem weight_sum (m : ℕ) (hr : 0 < r) (hu : r < 1) :
    Summable (fun n => weight m n * r^n) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one m
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr.le])
  have he := ((summable_nat_add_iff 1).mpr hs).mul_right r⁻¹
  refine he.congr fun n => ?_
  simp only [weight,Nat.cast_add,Nat.cast_one,pow_succ,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]

theorem localize_one (hk : K.push q = q) (S : Finset Site) :
    (source hk).localize S (Hilbert.tests q).one = (Hilbert.tests q).one := by
  have he := Reverse.stage_one (source hk) hk (Reverse.positive hk) S
  rw [← projection,constant] at he
  exact he

theorem slice_one (hk : K.push q = q) (j : ℕ) :
    (source hk).slice cubes (j+1) (Hilbert.tests q).one = 0 := by
  rw [Sample.slice,_root_.sub_apply,localize_one,localize_one,sub_self]

theorem slice_bound (hk : K.push q = q) (j : ℕ) (f : Hilbert q) :
    ‖(source hk).slice cubes (j+1) f‖ ≤ ‖f - (source hk).localize (cubes.box j) f‖ := by
  have h := (source hk).localize_norm (cubes.box (j+1)) (f - (source hk).localize (cubes.box j) f)
  rw [map_sub,(source hk).localize_large (cubes.increase (Nat.le_succ j))] at h
  exact h

theorem slice_norm (hk : K.push q = q) (j : ℕ) (f : Hilbert q) :
    ‖(source hk).slice cubes j f‖ ≤ ‖f‖ := by
  cases j with
  | zero => exact (source hk).localize_norm (cubes.box 0) f
  | succ j =>
    refine (slice_bound hk j f).trans ?_
    rw [Sample.localize_apply]
    have h := (source hk).best (cubes.box j) 0 f
    simp only [Tests.expand,Pi.zero_apply,zero_smul,sum_const_zero,sub_zero] at h
    exact h

def cutoff (H n : ℕ) := H * (n+1)^3

/-- Beyond a cubic cutoff the L² increments have a geometric tail,
uniformly in the number of posterior steps. -/
def Localization (hk : K.push q = q) (H : ℕ) (r C : ℝ) : Prop :=
  ∀ (t n : ℕ) (a : (↥(cubes.box n) → A) → ℝ) (j : ℕ), cutoff H n < j →
    let f := (Hilbert.tests q).expand (cubes.box n) a
    ‖(source hk).slice cubes j ((step hk ^ t) f)‖ ≤ C * ((j+1:ℝ)*r^j) * ‖f‖

theorem Localization.spatial (hs : Localization hk H r C) (hr : 0 < r) (hu : r < 1) (m : ℕ) :
    Spatial hk (weight m) := by
  refine ⟨weight_one m,?_⟩
  intro t S a
  obtain ⟨n,hn⟩ := cubes.cover S
  rw [(Hilbert.tests q).expand_refine hn]
  let f := (Hilbert.tests q).expand (cubes.box n) (a ∘ Reading.project hn)
  have h := (weight_sum (m+1) hr hu).mul_left (C * ‖f‖)
  refine h.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (cutoff H n)] with j hj
  change ‖weight m j * ‖(source hk).slice cubes j ((step hk ^ t) f)‖‖ ≤ _
  have hp := zero_le_one.trans (weight_one m j)
  rw [Real.norm_of_nonneg (mul_nonneg hp (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (hs t n (a ∘ Reading.project hn) j hj) hp).trans_eq ?_
  change weight m j * (C * ((j+1:ℝ)*r^j) * ‖f‖) = C * ‖f‖ * (weight (m+1) j * r^j)
  rw [weight,weight,pow_succ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit
