module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Restore
import Mathlib.Tactic.Ring

/-! Sum the marked directions of a complete deterministic update.
The Lipschitz and sup bounds are on the derivative itself, so the
same estimate is available for every output letter. -/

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

private theorem coordinate_sum (D : (I → ℝ) →L[ℝ] ℝ) (x : I → ℝ) :
    D x = ∑ a, x a * D (Pi.single a 1) := by
  have h : (∑ a, x a • (Pi.single a 1 : I → ℝ)) = x := by
    simp_rw [← Pi.single_smul,smul_eq_mul,mul_one]
    exact Finset.univ_sum_single x
  simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg D h).symm

private theorem expand {X : I → Observable}
    (D : (I → ℝ) → (I → ℝ) →L[ℝ] ℝ) :
    (fun σ => D (collect l m w z Y σ) (collect l m w z X σ)) =
      ∑ a, ∑ j ∈ box m, (w a j*z) • (cell l (X a) j *
        ((fun x => D x (Pi.single a 1)) ∘ collect l m w z Y)) := by
  funext σ
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Function.comp_apply]
  rw [coordinate_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [collect,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

open Filter

theorem linear (hH : 0 < H) (hp : Pin H) (g : Growth ν α C)
    (I : Type) [Fintype I] (M : ℝ) (hW : 0 ≤ W) (ha : 0 ≤ A)
    {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {l : ℕ} {z d : ℝ} {X Y : I → Observable}
        {w : I → Site → ℝ} {D : (I → ℝ) → (I → ℝ) →L[ℝ] ℝ},
      1 ≤ l → 0 ≤ d → |Stair.multiplier ν m l z| ≤ 2 →
      (∀ a i, w a i ≠ 0 → gap 0 i + (width m/N + 1)/100 ≤ m) →
      (∀ a, Remainder ν α l (X a) d) → (∀ a, Marker ν l (Y a) M) →
      (∀ a j, j ∈ box m → |w a j| ≤ W/(width m:ℝ)^3) →
      Continuous D → (∀ x, ‖D x‖ ≤ A) → (∀ x y, ‖D x - D y‖ ≤ A * ‖x-y‖) →
      projected (combine m l) (fun σ => D (collect l m w z Y σ) (collect l m w z X σ)) ≤
        ε*d := by
  let δ := ε / (Fintype.card I * W + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [full hH hp g I M hW ha hN hδ] with m hm
  intro l z d X Y w D hl hd hz hr hx hy hw hc hb hφ
  let f := fun (a : I) x => D x (Pi.single a 1)
  let B (a : I) (j : Site) := cell l (X a) j * (f a ∘ collect l m w z Y)
  have hf (a : I) : Continuous (f a) := hc.clm_apply continuous_const
  have ht (a : I) (j : Site) : Continuous (B a j) :=
    (cell_continuous l (hx a).continuous j).mul
      ((hf a).comp (collect_continuous fun b => (hy b).continuous))
  let L := combine m l
  have hcoord (T : (I → ℝ) →L[ℝ] ℝ) (a : I) : |T (Pi.single a 1)| ≤ ‖T‖ := by
    simpa only [Real.norm_eq_abs,Pi.norm_single,abs_one,mul_one] using
      T.le_opNorm (Pi.single a 1)
  have hs (a : I) : projected L (∑ i ∈ box m, (w a i*z) • B a i) ≤ W*δ*d := by
    refine sum_gradient L (B a) (w a) hW hδ.le hd (fun i _ => ht a i) (hw a) ?_
    intro i hi h
    exact hm hl hz hi (hr a i h) (hx a) hy hw (hf a)
      (fun x => (hcoord _ a).trans (hb x))
      (fun x y => (hcoord (D x - D y) a).trans (hφ x y))
  rw [expand]
  refine (projected_sum L Finset.univ
    (fun a => ∑ i ∈ box m, (w a i*z) • B a i)
    (fun a _ => ?_)).trans ?_
  · rw [show (∑ i ∈ box m, (w a i*z) • B a i) =
        (fun σ => ∑ i ∈ box m, ((w a i*z) • B a i) σ) by
          funext σ
          exact Finset.sum_apply ..]
    exact continuous_finsetSum _ fun i _ => (ht a i).const_smul (w a i*z)
  refine (Finset.sum_le_card_nsmul _ _ (W*δ*d) (fun a _ => hs a)).trans ?_
  rw [Finset.card_univ,nsmul_eq_mul,← mul_assoc,← mul_assoc]
  have hh : (Fintype.card I:ℝ)*W*δ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  exact mul_le_mul_of_nonneg_right hh hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
