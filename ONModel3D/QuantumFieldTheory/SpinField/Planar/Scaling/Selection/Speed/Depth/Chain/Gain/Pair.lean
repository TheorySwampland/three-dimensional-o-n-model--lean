module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Triple
import Mathlib.Tactic.Ring

/-! A distance shell of marker means has a uniform weighted pair
bound even with the correlated absolute prediction at its center.
The two cases use the same coarse inverse-square kernel. -/

@[expose] public section
noncomputable section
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

def cell (l : ℕ) (G : Observable) (i : Site) : Observable :=
  G ∘ StatisticalMechanics.shift (center 0 l i)

def pairRate (C H M : ℝ) := (H+H^3*M^2)*rate C

theorem pairRate_nonneg (C M : ℝ) {H : ℝ} (hH : 0 ≤ H) : 0 ≤ pairRate C H M :=
  mul_nonneg (add_nonneg hH (mul_nonneg (pow_nonneg hH _) (sq_nonneg _))) (rate_nonneg _)

variable {ν : State} {α C H M z d : ℝ} {l m n : ℕ} {i j k : Site} {F G : Observable}

theorem cell_continuous (l : ℕ) (hg : Continuous G) (i : Site) : Continuous (cell l G i) :=
  hg.comp (continuous_shift _)

theorem cell_mass (hH : 0 < H) (hp : Pin H) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hn : 199 ≤ n) (hnb : n < width m) (hi : i ∈ box m)
    (hf : Continuous F) (hf' : DependsOn F (box (wallRadius l n) : Set Site))
    (hd : (∫ σ, |F σ| ∂(freeCube (wallRadius l n)).toMeasure) ≤ d) :
    (∫ σ, |cell l F i σ| ∂(freeCube (combine m l)).toMeasure) ≤ H*d :=
  (finite_one hH hp ((show 1 ≤ l+1 by omega).trans (wallRadius_large hl hn))
    (IsBoundedObservable.of_continuous hf) hf' (inside_parent hl hm hi hnb)).trans
      (mul_le_mul_of_nonneg_left hd hH.le)

theorem shell_pair (hH : 0 < H) (hp : Pin H) (g : Growth ν α C)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hz : |Stair.multiplier ν m l z| ≤ 2)
    (hn : 199 ≤ n) (hnb : n < width m) (hi : i ∈ box m)
    (hf : Continuous F) (hf' : DependsOn F (box (wallRadius l n) : Set Site))
    (hd : (∫ σ, |F σ| ∂(freeCube (wallRadius l n)).toMeasure) ≤ d)
    (hg : Continuous G) (hg' : DependsOn G (box l : Set Site)) (h₁ : ∀ σ, |G σ| ≤ 1)
    (hG : ∀ R, l ≤ R → prediction G R ≤ M * (leg ν R / leg ν l))
    (hj : j ∈ shell m i n) (hk : k ∈ shell m i n) :
    |∫ σ, |cell l F i σ| * ((z * cell l G j σ) * (z * cell l G k σ))
      ∂(freeCube (combine m l)).toMeasure| ≤
      pairRate C H M * d * (width m:ℝ)^2 * (((gap j k:ℝ)+1)^2)⁻¹ := by
  let π := freeCube (combine m l)
  let r := wallRadius l n
  have hd₀ : 0 ≤ d := (integral_nonneg fun _ => abs_nonneg _).trans hd
  have hh := rate_nonneg C
  have hmk := (Finset.mem_filter.mp hk).1
  have hmj := (Finset.mem_filter.mp hj).1
  have he (σ) : |cell l F i σ| * ((z * cell l G j σ) * (z * cell l G k σ)) =
      z^2 * (|cell l F i σ| * (cell l G j σ * cell l G k σ)) := by ring
  simp_rw [he]
  rw [integral_const_mul,abs_mul,abs_of_nonneg (sq_nonneg z)]
  rcases lt_or_ge (gap j k) 199 with hnear|hfar
  · have hb : |∫ σ, |cell l F i σ| * (cell l G j σ * cell l G k σ) ∂π.toMeasure| ≤ H*d := by
      refine (abs_integral_le_integral_abs.trans ?_).trans (cell_mass hH hp hl hm hn hnb hi hf hf' hd)
      refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        ((cell_continuous l hf i).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
        (.of_forall fun σ => ?_)
      simp only [abs_mul,abs_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((mul_le_of_le_one_right (abs_nonneg _) (h₁ _)).trans (h₁ _))
    refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
    have hD : H ≤ H+H^3*M^2 := le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul (near_price g hl hz hnear)
      (mul_le_mul_of_nonneg_right hD hd₀) (by positivity) (by positivity)).trans_eq
      (by unfold pairRate; ring)
  let s := wallRadius l (gap j k)
  have hls : l+1 ≤ s := wallRadius_large hl hfar
  have h₀ : 1 ≤ r := (show 1 ≤ l+1 by omega).trans (wallRadius_large hl hn)
  have hmax : gap j k < width m := within_width hmj hmk
  have hxz := shell_apart hl hn hk hj
  rw [gap_symm k j] at hxz
  have ht := triple hH hp h₀ (show 1 ≤ s by omega) hf hf' hg
    (hg'.mono (Finset.coe_subset.mpr (Cut.box_subset (by omega : l ≤ s-1))))
    (inside_parent hl hm hi hnb) (inside_parent hl hm hmj hmax)
    (inside_parent hl hm hmk hmax) (shell_apart hl hn hj hk) hxz (pair_apart hl hfar)
  have h₂ := pow_le_pow_left₀ (prediction_nonneg G s) (hG s (by omega)) 2
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul hd h₂ (sq_nonneg _) hd₀)
    (by positivity : 0 ≤ H^3)
  refine (mul_le_mul_of_nonneg_left (ht.trans h₃) (sq_nonneg z)).trans ?_
  have hD : H^3*M^2 ≤ H+H^3*M^2 := le_add_of_nonneg_left hH.le
  refine le_trans (le_of_eq ?_) ((mul_le_mul (far_price g hl hz hfar hmax)
    (mul_le_mul_of_nonneg_right hD hd₀) (by positivity) (by positivity)).trans_eq ?_)
  · unfold s
    ring
  unfold pairRate
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
