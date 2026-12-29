module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Moving
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Cut.Test
import Mathlib.Tactic.Positivity

/-! Uniform bounds in the regular moments allow both the inputs and
their centers to vary in the shell comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion
open Meet.Restart.Layer (shiftMap shiftMap_apply translate_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open Filter
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A}
    {hk : K.push q = q}

def MomentBounded (B : Set (regular hk)) : Prop :=
  ∀ m p : ℕ, 2 ≤ p → ∃ C ≥ (0:ℝ), ∀ f ∈ B, Moment.size hk m p f.val ≤ C

theorem moderate_of_bounded {B : Set (regular hk)} (hB : MomentBounded B)
    {f : ℕ → regular hk} (hf : ∀ n, f n ∈ B) : Moderate f := by
  intro p hp
  obtain ⟨C,hC,h⟩ := hB 0 p hp
  refine ⟨0,C,hC,.of_forall fun n => ?_⟩
  simpa only [Orbit.weight,pow_zero,mul_one] using
    (Insertion.by_slices hk (f n) p hp).trans (h _ (hf n))

theorem crop_close_of_bounded {B : Set (regular hk)} (hB : MomentBounded B)
    {f : ℕ → regular hk} (hf : ∀ n, f n ∈ B) {D : ℕ} {s : ℕ → ℕ}
    (hs : ∀ᶠ n in atTop, n ≤ D*(s n+1)) :
    Close (fun n => crop hk (s n) (f n)) f := by
  refine small_of_bounds fun p hp k => ?_
  obtain ⟨C,hC,h⟩ := hB k p hp
  refine ⟨((D:ℝ)+1)^k * C,?_⟩
  filter_upwards [hs] with n hn
  let g := crop hk (s n) (f n) - f n
  refine ((mul_le_mul_of_nonneg_left (Insertion.by_slices hk g p hp)
    (zero_le_one.trans (weight_one _ _))).trans ?_).trans
    (mul_le_mul_of_nonneg_left (h _ (hf n)) (by positivity))
  rw [Moment.size,← tsum_mul_left,Moment.size,← tsum_mul_left]
  refine ((Moment.total hk 0 p hp g).summable.mul_left _).tsum_le_tsum (fun j => ?_)
    ((Moment.total hk k p hp (f n)).summable.mul_left _)
  have he : (source hk).slice cubes j g.val =
      -(if j ≤ s n + 1 then 0 else (source hk).slice cubes j (f n).val) := by
    change (source hk).slice cubes j
      ((source hk).localize (cubes.box (s n+1)) (f n).val-(f n).val) = _
    rw [← neg_sub,map_neg,Sample.slice_residual]
  unfold Moment.price
  rw [he,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_neg ..),toReal_eLpNorm,lpNorm_neg]
  split
  · rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ..),toReal_eLpNorm,lpNorm_zero,mul_zero,mul_zero]
    exact mul_nonneg (by positivity) (Moment.price_nonneg hk k p _ _)
  rename_i hj
  rw [show Orbit.weight 0 j = 1 from pow_zero _,one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (compare_weight k (hn.trans
    (Nat.mul_le_mul_left D (by omega : s n + 1 ≤ j+1)))) lpNorm_nonneg

theorem moved_moderate_of_bounded {B : Set (regular hk)} (hB : MomentBounded B)
    {f : ℕ → regular hk} (hf : ∀ n, f n ∈ B) (hh : Homogeneous q) (x : ℕ → Site) :
    Moderate (fun n => shiftMap hk hh (x n) (f n)) := by
  intro p hp
  simpa only [moment,shiftMap_apply,translate_norm] using moderate_of_bounded hB hf p hp

theorem moved_close_of_bounded {B : Set (regular hk)} (hB : MomentBounded B)
    {f : ℕ → regular hk} (hf : ∀ n, f n ∈ B) (hh : Homogeneous q) (x : ℕ → Site)
    {s : ℕ → ℕ} {D : ℕ} (hs : ∀ᶠ n in atTop, n ≤ D*(s n+1)) :
    Close (fun n => shiftMap hk hh (x n) (crop hk (s n) (f n)))
      (fun n => shiftMap hk hh (x n) (f n)) := by
  intro p hp d
  simpa only [Pi.sub_apply,← map_sub,moment,shiftMap_apply,translate_norm] using
    (crop_close_of_bounded hB hf hs) p hp d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
