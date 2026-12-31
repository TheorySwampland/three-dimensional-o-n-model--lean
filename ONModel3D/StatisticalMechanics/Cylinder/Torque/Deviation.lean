module

public import ONModel3D.StatisticalMechanics.Cylinder.Torque.Local
import Mathlib.Tactic

/-! The cost of replacing the local reference spin by the mean of the whole prism. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque

open Finset MeasureTheory PhaseDiagram
open Typical (cube cube_inj)
open Conditional (Bound)
open FixedCenter.Large (prismMap)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldLaw stationary_fieldLaw)
open Cylinder.Periodic (T)
open Blocks (coefficient coefficient_pos)

section

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [CompactSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ}

theorem couple {a b x y : Ω → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha' : ∀ σ, |a σ| ≤ 1) (hb' : ∀ σ, |b σ| ≤ 1)
    (hx : Bound μ x K) (hy : Bound μ y K) :
    Bound μ (fun σ => 2 * (a σ * x σ - b σ * y σ)) (4 * K) := by
  have hd := (hx.mul ha zero_le_one ha').sub (hy.mul hb zero_le_one hb')
  exact (hd.mul (X := fun _ => 2) continuous_const (by norm_num : (0 : ℝ) ≤ 2)
    (fun _ => by norm_num)).mono (by ring_nf; exact le_rfl)

theorem sum_bound {I : Type} (S : Finset I) (f : I → Ω → ℝ)
    (hf : ∀ i ∈ S, Bound μ (f i) K) :
    Bound μ (fun σ => ∑ i ∈ S, f i σ) (S.card * K) := by
  simpa only [sum_const, nsmul_eq_mul] using Bound.sum (s := S) (a := fun _ => K) (f := f) hf

end

variable {N L : ℕ+} {β h : ℝ} {r n : ℕ} [NeZero r]

theorem deviation_bound (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (hn : 0 < n) (hnL : n ≤ L.val) (c : Fin N) (i : T (r * L.val) L) :
    Bound (Ghost.law N β (prismMap (r * L.val) L.val) h)
      (fun σ => average (prismMap (r * L.val) L.val) n i c σ - torusMean σ c)
      (coefficient β r / √n) := by
  let p := prismMap (r * L.val) L.val
  let B := (cube n).image p
  let ρ := fieldLaw β p (0 : Fin N) h
  have hi : Set.InjOn p (cube n : Set Site) := cube_inj (Nat.le_mul_of_pos_left _ hr) hnL
  have hc : Continuous (fun σ : T (r * L.val) L → Spin N => torusMean σ c) :=
    (EuclideanSpace.proj c).continuous.comp (continuous_torusMean _ _)
  refine ⟨(continuous_average p n i c).sub hc, ?_⟩
  have he : (fun σ => average p n i c σ - torusMean σ c) =
      (fun σ => PhaseDiagram.Periodic.blockMean B (torusShift i σ) c -
        torusMean (torusShift i σ) c) := by
    funext σ
    rw [Blocks.shift_mean]
    simp only [average, Typical.Sample.block_coord, B, sum_image hi, card_image_of_injOn hi,
      torusShift]
  change lpNorm (fun σ => average p n i c σ - torusMean σ c) 4 ρ.toMeasure ≤ _
  rw [he]
  refine (Blocks.stationary (stationary_fieldLaw β p (0 : Fin N) h) i
    ((Blocks.continuous_average c B).sub hc)).trans_le ?_
  exact Blocks.gap_bound hβ hr hL 0 h c hn hnL

theorem error_bound (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (hn : 0 < n) (hnL : n ≤ L.val) (u : Site) (c : Fin N) (i : T (r * L.val) L) :
    Bound (Ghost.law N β (prismMap (r * L.val) L.val) h)
      (error (prismMap (r * L.val) L.val) n u c i) (4 * (coefficient β r / √n)) := by
  let p := prismMap (r * L.val) L.val
  let U (a : Fin N) (σ : T (r * L.val) L → Spin N) := (σ i).val a
  have hu (a : Fin N) : Continuous (U a) := by unfold U; fun_prop
  have hs (a : Fin N) (σ : T (r * L.val) L → Spin N) : |U a σ| ≤ 1 :=
    (PiLp.norm_apply_le (σ i).val a).trans_eq (norm_eq_of_mem_sphere (σ i))
  have hd (a : Fin N) := deviation_bound (h := h) hβ hr hL hn hnL a (i - p u)
  have hh := couple (hu 0) (hu c) (hs 0) (hs c) (hd c) (hd 0)
  have he : error p n u c i = fun σ =>
      2 * (U 0 σ * (average p n (i - p u) c σ - torusMean σ c) -
        U c σ * (average p n (i - p u) 0 σ - torusMean σ 0)) := by
    funext σ
    unfold error arrow Blocks.mark U
    ring
  rw [he]
  exact hh

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque
end
