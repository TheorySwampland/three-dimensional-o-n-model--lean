module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Quadratic
import Mathlib.Tactic.Ring

/-! Sum a whole distance band before taking the absolute value.
Both the first and second moments use the same central prediction
as a weight. -/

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

variable {ν : State} {α C H M z d W A : ℝ} {l m n : ℕ} {i : Site}
    {F G : Observable} {w : Site → ℝ}

theorem weighted_band (hH : 0 < H) (hp : Pin H) (g : Growth ν α C)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hz : |Stair.multiplier ν m l z| ≤ 2)
    (hn : 199 ≤ n) (hnb : n < width m) (hi : i ∈ box m)
    (hf : Continuous F) (hf' : DependsOn F (box (wallRadius l n) : Set Site))
    (hd : (∫ σ, |F σ| ∂(freeCube (wallRadius l n)).toMeasure) ≤ d)
    (hg : Continuous G) (hg' : DependsOn G (box l : Set Site)) (h₁ : ∀ σ, |G σ| ≤ 1)
    (hG : ∀ R, l ≤ R → prediction G R ≤ M * (leg ν R / leg ν l))
    (hW : 0 ≤ W) (hw : ∀ j ∈ shell m i n, |w j| ≤ W / ((n:ℝ)+1))
    (hA : 0 ≤ A) (hcount : (∑ j ∈ shell m i n, ∑ k ∈ shell m i n,
      (((gap j k:ℝ)+1)^2)⁻¹) ≤ A*((n:ℝ)+1)^4) :
    (∫ σ, |cell l F i σ| * |∑ j ∈ shell m i n, w j * (z * cell l G j σ)|
      ∂(freeCube (combine m l)).toMeasure) ≤
      (H + pairRate C H M * A)*d * (W * width m * ((n:ℝ)+1)) := by
  have hd₀ : 0 ≤ d := (integral_nonneg fun _ => abs_nonneg _).trans hd
  have hr := pairRate_nonneg C M hH.le
  have hy (j : Site) : Continuous (fun σ => z * cell l G j σ) :=
    continuous_const.mul (cell_continuous l hg j)
  let π := (freeCube (combine m l)).toMeasure
  have hb := quadratic π (fun σ => |cell l F i σ|) (fun j σ => z * cell l G j σ) w
    (cell_continuous l hf i).abs (fun j _ => hy j) hw hW
    (by positivity : 0 ≤ pairRate C H M * d * (width m:ℝ)^2)
    (fun j hj k hk => shell_pair hH hp g hl hm hz hn hnb hi hf hf' hd hg hg' h₁ hG hj hk)
    hcount
  refine weighted_first π (fun σ => |cell l F i σ|)
    (fun σ => ∑ j ∈ shell m i n, w j * (z * cell l G j σ)) (cell_continuous l hf i).abs
    (continuous_finsetSum _ fun j _ => continuous_const.mul (hy j))
    (fun _ => abs_nonneg _) (by positivity) (by positivity) ?_ ?_
  · exact (cell_mass hH hp hl hm hn hnb hi hf hf' hd).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hr hA)) hd₀)
  refine hb.trans ?_
  rw [add_mul,add_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
