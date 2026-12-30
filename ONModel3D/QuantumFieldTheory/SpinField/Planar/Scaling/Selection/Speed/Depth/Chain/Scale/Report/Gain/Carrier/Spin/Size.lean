module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Growth
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Volume
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Norms in the free cube around a wall. A wall prediction does not
increase a norm, and the sum of many copies costs only a small power of
their number in a high norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory StatisticalMechanics
open Critical Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {H : ℝ} {r R t n w : ℕ} {F X Y : Ω → ℝ}

/-- The norm of order `w` in the free cube around a wall of radius `r`. -/
def size (w r : ℕ) (X : Ω → ℝ) : ℝ := lpNorm X w (freeCube r).toMeasure

theorem size_nonneg (w r : ℕ) (X : Ω → ℝ) : 0 ≤ size w r X := lpNorm_nonneg

theorem bounded_memLp (hX : IsBoundedObservable X) (μ : ProbabilityMeasure Ω) (p : ℝ≥0∞) :
    MemLp X p μ.toMeasure := by
  obtain ⟨B,hB⟩ := hX.2
  exact MemLp.of_bound hX.1.aestronglyMeasurable B (.of_forall hB)

theorem size_pow (hX : IsBoundedObservable X) (w r : ℕ) :
    size (w+1) r X^(w+1) = ∫ σ, |X σ|^(w+1) ∂(freeCube r).toMeasure := by
  rw [size,lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
    hX.1.aestronglyMeasurable,ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_eq_abs]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) (show w+1 ≠ 0 by omega)

theorem size_one (hX : IsBoundedObservable X) (r : ℕ) :
    size 1 r X = ∫ σ, |X σ| ∂(freeCube r).toMeasure := by
  simpa only [zero_add,pow_one] using size_pow hX 0 r

theorem size_add (hX : IsBoundedObservable X) (hw : 1 ≤ w) (r : ℕ) :
    size w r (fun σ => X σ+Y σ) ≤ size w r X+size w r Y :=
  lpNorm_add_le (bounded_memLp hX _ _) (by exact_mod_cast hw)

theorem size_mono (hY : IsBoundedObservable Y) (h : ∀ σ, |X σ| ≤ Y σ) (hX : Measurable X) (w r : ℕ) :
    size w r X ≤ size w r Y := by
  rw [size,size,← toReal_eLpNorm,← toReal_eLpNorm]
  refine ENNReal.toReal_mono (bounded_memLp hY _ _).ne (eLpNorm_mono_real
    hX.aestronglyMeasurable h)

theorem size_order (hX : IsBoundedObservable X) {v w : ℕ} (h : v ≤ w) (r : ℕ) :
    size v r X ≤ size w r X := by
  rw [size,size,← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono (bounded_memLp hX _ _).ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast h))

theorem size_bound {B : ℝ} (hB : ∀ σ, |X σ| ≤ B) (hX : Measurable X) (w r : ℕ) :
    size (w+1) r X ≤ B := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (exterior 0))
  have hX' : IsBoundedObservable X := ⟨hX,B,hB⟩
  refine (pow_le_pow_iff_left₀ (size_nonneg _ _ _) hB₀ (show w+1 ≠ 0 by omega)).mp ?_
  rw [size_pow hX']
  refine (integral_mono_of_nonneg (.of_forall fun σ => by positivity) (integrable_const (B^(w+1)))
    (.of_forall fun σ => pow_le_pow_left₀ (abs_nonneg _) (hB σ) _)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

/-- An average inside the cube of the wall keeps the free law. -/
theorem free_average {β : ℕ} (hr : 0 < r) (hβ : β ≤ r) (hX : IsBoundedObservable X) :
    ∫ σ, fromWall β X σ ∂(freeCube r).toMeasure = ∫ σ, X σ ∂(freeCube r).toMeasure := by
  have hG : IsBoundedObservable (fromWall β X) := hX.gibbsAverage (box (β-1))
  rw [← wall_integral hr (hX.integrable (freeCube r)),← wall_integral hr (hG.integrable (freeCube r))]
  have h := gibbsAverage_tower (show box (β-1) ⊆ box (r-1) from
    Cut.box_subset (Nat.sub_le_sub_right hβ 1)) hX
  exact congrArg (fun Z : Ω → ℝ => ∫ σ, Z σ ∂(freeCube r).toMeasure) h

theorem size_wall {β : ℕ} (hr : 0 < r) (hβ : β ≤ r) (hX : IsBoundedObservable X) (w : ℕ) :
    size (w+1) r (fromWall β X) ≤ size (w+1) r X := by
  have hG : IsBoundedObservable (fromWall β X) := hX.gibbsAverage (box (β-1))
  refine (pow_le_pow_iff_left₀ (size_nonneg _ _ _) (size_nonneg _ _ _)
    (show w+1 ≠ 0 by omega)).mp ?_
  rw [size_pow hX,size_pow hG]
  have hp : IsBoundedObservable fun σ => |X σ|^(w+1) := by
    obtain ⟨B,hB⟩ := hX.2
    refine ⟨hX.1.abs.pow_const _,B^(w+1),fun σ => ?_⟩
    rw [abs_pow,abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB σ) _
  have hG' : IsBoundedObservable fun σ => |fromWall β X σ|^(w+1) := by
    obtain ⟨B,hB⟩ := hG.2
    refine ⟨hG.1.abs.pow_const _,B^(w+1),fun σ => ?_⟩
    rw [abs_pow,abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB σ) _
  rw [← free_average hr hβ hp]
  refine integral_mono (hG'.integrable _) ((hp.gibbsAverage (box (β-1))).integrable _) fun σ => ?_
  let κ := updateLaw betaChi (box (β-1)) σ
  have hi : Integrable (fun τ => |X τ|) κ.toMeasure := (hX.integrable κ).abs
  have h₁ : |fromWall β X σ| ≤ ∫ τ, |X τ| ∂κ.toMeasure := abs_integral_le_integral_abs
  have hc : ConvexOn ℝ (Set.Ici (0:ℝ)) fun x => x^(w+1) := convexOn_pow (w+1)
  exact (pow_le_pow_left₀ (abs_nonneg _) h₁ _).trans (hc.map_integral_le
    (continuous_pow (w+1)).continuousOn isClosed_Ici (.of_forall fun τ => abs_nonneg _) hi
    (hp.integrable κ))

theorem gather_abs (t n : ℕ) (X : Ω → ℝ) (σ : Ω) : |gather t n X σ| ≤ gather t n (fun τ => |X τ|) σ :=
  abs_sum_le_sum_abs _ _

/-- The norm of a sum of copies in a large free cube. -/
theorem size_gather (hH : 0 < H) (hp : Pin H) (w q : ℕ) (hq : 0 < q) : ∃ C > (0:ℝ),
    ∀ {r R t n : ℕ} {F : Ω → ℝ}, 1 ≤ r → 16*r < t*q → IsBoundedObservable F →
      DependsOn F (box r : Set Site) →
      (∀ e ∈ box n, StatisticalMechanics.move (t • e) (box (4*r)) ⊆ box (4*R)) →
      size (w+1) R (gather t n F) ≤ C*(((box n).card:ℝ)^((w+1:ℕ):ℝ)⁻¹*size (w+1) r F+
        (box n).card*size 1 r F) := by
  obtain ⟨C,hC,hgrow⟩ := growth hH hp w q hq
  refine ⟨max C 1,by positivity,?_⟩
  intro r R t n F hr hq' hF hs hl
  have hF' : IsBoundedObservable fun σ => |F σ| := by
    obtain ⟨B,hB⟩ := hF.2
    exact ⟨hF.1.abs,B,fun σ => by rw [abs_abs]; exact hB σ⟩
  have h := hgrow hr hq' hF' (fun σ => abs_nonneg _) (fun σ τ e => congrArg abs (hs e)) hl
  let N : ℝ := (box n).card
  let x := N^((w+1:ℕ):ℝ)⁻¹*size (w+1) r F
  let y := N*size 1 r F
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hx : 0 ≤ x := mul_nonneg (Real.rpow_nonneg hN _) (size_nonneg _ _ _)
  have hy : 0 ≤ y := mul_nonneg hN (size_nonneg _ _ _)
  have hx' : x^(w+1) = N*∫ σ, |F σ|^(w+1) ∂(freeCube r).toMeasure := by
    unfold x
    rw [mul_pow,Real.rpow_inv_natCast_pow hN (show w+1 ≠ 0 by omega),size_pow hF]
  have hy' : y^(w+1) = (N*∫ σ, |F σ| ∂(freeCube r).toMeasure)^(w+1) := by
    unfold y
    rw [size_one hF]
  have hgb := gather_bounded t n hF'
  refine (size_mono hgb (gather_abs t n F) (gather_bounded t n hF).1 _ _).trans ?_
  have hM : 0 ≤ max C 1 := zero_le_one.trans (le_max_right _ _)
  refine (pow_le_pow_iff_left₀ (size_nonneg _ _ _) (mul_nonneg hM (add_nonneg hx hy))
    (show w+1 ≠ 0 by omega)).mp ?_
  have hpos (σ : Ω) : 0 ≤ gather t n (fun τ => |F τ|) σ := sum_nonneg fun _ _ => abs_nonneg _
  rw [size_pow hgb]
  simp only [abs_of_nonneg (hpos _)]
  refine h.trans ?_
  change C*(N*_+(N*_)^(w+1)) ≤ _
  rw [← hx',← hy']
  calc
    _ ≤ (max C 1)^(w+1)*(x+y)^(w+1) :=
      mul_le_mul ((le_max_left C 1).trans (le_self_pow₀ (le_max_right C 1)
        (show w+1 ≠ 0 by omega))) (pow_add_pow_le hx hy (show w+1 ≠ 0 by omega))
          (by positivity) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
