module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Digit.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Digit.Uniform
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! Whole-plane digit matrices at the actual varying depths of the
samples have the correct weak limit. First keep a common low block
and then remove its two uniform error bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Digit

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Plane (Bit block block_mono mem_block)
open Equator.Plane.Bridge (Row Config)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (atom sampleAtom restrict Whole)
open Equator.Loop.Time.Light.Edge
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {B : Finset UniqueCFT.Entropy.Sweep.Site} {s t : Finset Bit} {i d k : ℕ}

attribute [local irreducible] restrict sampleAtom digit

include hW

private theorem fixed_limit (i : ℕ) (M : Matrix (Row (block k B)) (Row (block k B)) ℂ)
    (hM : ‖M‖ ≤ 1) (z : Row s) (w : Row t) :
    Tendsto (fun q : ℕ × ℕ => ⟪sampleAtom (i,q) z,
      Coarse.act (block k B) M (i,q) (sampleAtom (i,q) w)⟫_ℂ) W
      (𝓝 ⟪atom ν z,digit hν _ M (atom ν w)⟫_ℂ) :=
  sample_limit hν hW i (fun _ => M) (fun _ => hM) tendsto_const_nhds z w

private theorem fixed_compare (i : ℕ) (M : Matrix (Row (block k B)) (Row (block k B)) ℂ)
    (N : Matrix (Row (block d B)) (Row (block d B)) ℂ) (hM : ‖M‖ ≤ 1) (hN : ‖N‖ ≤ 1)
    (hr : ∀ p : Index, block k B ⊆ Patch.total p →
      Reduced B d p 1 (Coarse.act (block k B) M p) (Coarse.act (block d B) N p))
    (z : Row s) (w : Row t) (hs : ∀ j ∈ s, j.2 < d) (ht : ∀ j ∈ t, j.2 < d) :
    ‖⟪atom ν z,digit hν _ M (atom ν w)⟫_ℂ - ⟪atom ν z,digit hν _ N (atom ν w)⟫_ℂ‖ ≤
      4 * budget B d := by
  apply le_of_tendsto ((fixed_limit hν hW i M hM z w).sub (fixed_limit hν hW i N hN z w)).norm
  filter_upwards [eventually_bits hW s i,eventually_bits hW t i,eventually_bits hW (block k B) i]
    with q hz hw hp
  simpa only [mul_one] using hr (i,q) hp _ _ 1 1 (smooth_cylinder hz z hs) (smooth_cylinder hw w ht)

variable (i : ℕ) (X : Ultra.operators Wave.Layer) (hX : ∀ p, ‖X.val p‖ ≤ 1)
    (A : ∀ q : ℕ × ℕ, Matrix (Row (block q.2 B)) (Row (block q.2 B)) ℂ)
    (hA : ∀ q, ‖A q‖ ≤ 1)
    (he : ∀ᶠ q in W, Coarse.act (block q.2 B) (A q) (i,q) = X.val (i,q))

omit hW in
def reading (q : ℕ × ℕ) : Whole ν →L[ℂ] Whole ν := digit hν _ (A q)

omit hW in
include hA in
theorem reading_bound (q : ℕ × ℕ) : ‖reading hν A q‖ ≤ 1 :=
  (digit_bound hν _ (A q)).trans (hA q)

include hX hA he

private theorem compare (z : Row s) (w : Row t)
    (hs : ∀ j ∈ s, j.2 < d) (ht : ∀ j ∈ t, j.2 < d) :
    ‖⟪atom ν z,rowWeak ν W i X (atom ν w)⟫_ℂ -
      ⟪atom ν z,weak W (reading hν A) (reading_bound hν A hA) (atom ν w)⟫_ℂ‖ ≤
        8 * budget B d := by
  have hh (q : ℕ × ℕ) : ∃ N : Matrix (Row (block d B)) (Row (block d B)) ℂ, ‖N‖ ≤ 1 ∧
      (d ≤ q.2 → ∀ p : Index, block q.2 B ⊆ Patch.total p →
       Reduced B d p 1 (Coarse.act (block q.2 B) (A q) p) (Coarse.act (block d B) N p)) := by
    by_cases h : d ≤ q.2
    · obtain ⟨N,hN,hr⟩ := uniform_block h (A q) (hA q)
      exact ⟨N,hN,fun _ => hr⟩
    exact ⟨0,by simp,fun hx => (h hx).elim⟩
  choose N hN hr using hh
  have hl := cylinder_limit hν hW i (fun q => X.val (i,q)) (fun q => hX (i,q)) z w
    (rowWeak_inner ν W i X (atom ν z) (atom ν w))
  have hw := weak_inner W (reading hν A) (reading_bound hν A hA) (atom ν z) (atom ν w)
  have h := ((hl.sub hw).sub (fixed_error hν hW i N hN z w)).norm
  rw [sub_zero] at h
  apply le_of_tendsto h
  have hfit : ∀ᶠ q : ℕ × ℕ in W, block q.2 B ⊆ Patch.total (i,q) := by
    apply Eventually.filter_mono hW
    refine eventually_curry_iff.mpr ?_
    filter_upwards [Equator.Plane.Limit.eventually_layer B] with n hn
    exact .of_forall fun k => block_mono le_rfl hn
  filter_upwards [he,hfit,(digits_row hW).eventually (eventually_ge_atTop d),
    eventually_bits hW s i,eventually_bits hW t i] with q hq hf hd hz hw'
  have h₁ := hr q hd (i,q) hf _ _ 1 1 (smooth_cylinder hz z hs) (smooth_cylinder hw' w ht)
  rw [hq] at h₁
  have h₂ := fixed_compare hν hW i (A q) (N q) (hA q) (hN q) (hr q hd) z w hs ht
  rw [sub_sub_sub_comm]
  refine (norm_sub_le ..).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

theorem weak_full (x y : Whole ν) :
    Tendsto (fun q => ⟪x,digit hν _ (A q) y⟫_ℂ) W (𝓝 ⟪x,rowWeak ν W i X y⟫_ℂ) := by
  have hh : rowWeak ν W i X = weak W (reading hν A) (reading_bound hν A hA) := by
    refine Coarse.ext ν ?_
    intro s z t w
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    have h := (tendsto_budget B).const_mul 8
    rw [mul_zero] at h
    apply ge_of_tendsto h
    filter_upwards [avoid s,avoid t] with d hs ht
    exact compare hν hW i X hX A hA he z w hs ht
  rw [hh]
  exact weak_inner W (reading hν A) _ x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Digit
end
