module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Stencil
import Mathlib.Tactic.Ring

/-! Pair the signed remainder with a Lipschitz function of all
retained coarse coordinates. Projection is taken before the
absolute value, so each difference is tested on its own wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics LayerBridge.Surface
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Prediction (gap gap_cast gap_symm gap_triangle gap_le surround)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open StatisticalMechanics renaming move → translated

open Equator.Window.Ramp.Budget.Plan.Scale
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Selection.Observation.Estimate
open scoped Classical

variable {ν : State} {α C H M z d W A P : ℝ} {l m n : ℕ} {i : Site}
    {F : Observable} {I : Type} [Fintype I] {w : I → Site → ℝ}
    {Y : I → Observable} {φ : (I → ℝ) → ℝ}

private theorem weighted_difference {D : ℝ}
    (π : State) (G : Observable) (U V : SpinConfiguration 2 → I → ℝ)
    (B : I → Observable)
    (hg : Continuous G) (hu : Continuous U) (hv : Continuous V)
    (hb : ∀ a, Continuous (B a)) (hc : Continuous φ)
    (ha : 0 ≤ A) (hφ : ∀ x y, |φ x - φ y| ≤ A * ‖x-y‖)
    (hd : ∀ σ, ‖U σ - V σ‖ ≤ ∑ a, |B a σ|)
    (he : ∀ a, |z| * (∫ σ, |G σ| * |B a σ| ∂π.toMeasure) ≤ D) :
    |z| * (∫ σ, |G σ| * |φ (U σ) - φ (V σ)| ∂π.toMeasure) ≤
      Fintype.card I * (A * D) := by
  have hj (a : I) (_ : a ∈ Finset.univ) :
      Integrable (fun σ => |G σ| * |B a σ|) π.toMeasure :=
    (hg.abs.mul (hb a).abs).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h :
      (∫ σ, |G σ| * |φ (U σ) - φ (V σ)| ∂π.toMeasure) ≤
        A * ∑ a, ∫ σ, |G σ| * |B a σ| ∂π.toMeasure := by
    rw [← integral_finsetSum _ hj,← integral_const_mul]
    refine integral_mono
      ((hg.abs.mul ((hc.comp hu).sub (hc.comp hv)).abs).integrable_of_hasCompactSupport
        (.of_compactSpace _)) ((integrable_finsetSum _ hj).const_mul A) (fun σ => ?_)
    change |G σ| * |φ (U σ) - φ (V σ)| ≤ A * ∑ a, |G σ| * |B a σ|
    rw [← Finset.mul_sum,mul_left_comm A]
    exact mul_le_mul_of_nonneg_left ((hφ _ _).trans
      (mul_le_mul_of_nonneg_left (hd σ) ha)) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rw [mul_left_comm,Finset.mul_sum,Finset.mul_sum]
  exact (Finset.sum_le_card_nsmul _ _ (A*D)
    (fun a _ => mul_le_mul_of_nonneg_left (he a) ha)).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul])

theorem Remainder.increment (hf : Remainder ν α l F d) (hp : Estimate ν α M P)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hz : |Stair.multiplier ν m l z| ≤ 2)
    (hn : n < width m) (hi : i ∈ box m) (hr : gap 0 i + (n+1)/100 ≤ m)
    (hy : ∀ a, Marker ν l (Y a) M)
    (hW : 0 ≤ W) (hw : ∀ a j, j ∈ box m → |w a j| ≤ W/(width m:ℝ)^3)
    (hc : Continuous φ) (ha : 0 ≤ A) (hφ : ∀ x y, |φ x - φ y| ≤ A * ‖x-y‖) :
    let T := fun k => φ ∘ stencil l m w z Y i k
    |z| * projected (combine m l) (cell l F i * (T n - T (n+1))) ≤
      (Fintype.card I * A * P * (2*W)) * d * cost α n / width m := by
  intro T
  have ht (k) : Continuous (T k) := hc.comp (stencil_continuous fun a => (hy a).continuous)
  have hd : DependsOn (T n - T (n+1))
      (translated (center 0 l i) (box (wallRadius l n)) : Set Site)ᶜ := by
    intro σ τ he
    have hh (k) (hk : n ≤ k) : T k σ = T k τ := by
      refine congrArg φ (stencil_outside hl (fun a => (hy a).support) ?_)
      have hsub : wallRadius l n ≤ wallRadius l k :=
        Nat.mul_le_mul_right l (Nat.div_le_div_right (Nat.add_le_add_right hk 1))
      exact fun x hx => he x fun hu => hx (Finset.map_subset_map.mpr (Cut.box_subset hsub) hu)
    exact congrArg₂ (· - ·) (hh n le_rfl) (hh (n+1) (Nat.le_succ _))
  refine (mul_le_mul_of_nonneg_left (hf.project hl hr ((ht n).sub (ht _)) hd)
    (abs_nonneg _)).trans ?_
  let B := fun a => band l m i n (stepWeight i n (w a)) z (Y a)
  have hs (k) : Continuous (stencil l m w z Y i k) :=
    stencil_continuous fun a => (hy a).continuous
  have hh := weighted_difference (freeCube (reference (combine m l)))
    (cell l (visible l n F) i) _ _ B
    (cell_continuous l (visible_continuous l n hf.continuous) i)
    (hs n) (hs (n+1)) (fun a => band_continuous _ _ _ _ _ _ (hy a).continuous)
    hc ha hφ (fun σ => stencil_norm σ)
    (fun a => hp hl hm hz hn hi hr hf (hy a) (mul_nonneg zero_le_two hW)
      (stepWeight_bound hw a))
  exact hh.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
