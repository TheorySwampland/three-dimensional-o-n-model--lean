module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.View

/-! The moving distance band reads only the child cells inside
the parent. This permits one volume comparison after projection. -/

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

variable {ν : State} {α C H M z d W A : ℝ} {l m n : ℕ} {i : Site}
    {F G : Observable} {w : Site → ℝ}

def band (l m : ℕ) (i : Site) (n : ℕ) (w : Site → ℝ) (z : ℝ) (G : Observable) :
    Observable := fun σ => ∑ j ∈ shell m i n, w j * (z * cell l G j σ)

theorem band_continuous (l m : ℕ) (i : Site) (n : ℕ) (w : Site → ℝ) (z : ℝ)
    (hg : Continuous G) : Continuous (band l m i n w z G) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_const.mul (cell_continuous l hg j))

theorem band_support (hg : DependsOn G (box l : Set Site)) :
    DependsOn (band l m i n w z G) (box (combine m l) : Set Site) := by
  intro σ τ he
  refine Finset.sum_congr rfl fun j hj => congrArg (fun u => w j * (z * u)) ?_
  exact shift_dependsOn hg (center 0 l j)
    (fun x hx => he x (cell_inside (Finset.mem_filter.mp hj).1 hx))

theorem Remainder.local_mean (h : Remainder ν α l F d)
    (hH : 0 < H) (hp : Pin H) (hm : 1 ≤ m) (hi : i ∈ box m) :
    (∫ σ, |cell l F i σ| ∂(freeCube (reference (combine m l))).toMeasure) ≤ H*d := by
  have he := h.support.mono
    (Finset.coe_subset.mpr (Cut.box_subset (by unfold reference width; omega : l ≤ reference l)))
  exact (finite_one hH hp (by unfold reference width; omega : 1 ≤ reference l)
    (IsBoundedObservable.of_continuous h.continuous) he (child_box l hm hi (.inl le_rfl))).trans
    (mul_le_mul_of_nonneg_left h.mean hH.le)

theorem Remainder.band_bound (h : Remainder ν α l F d) (hH : 0 < H) (hp : Pin H)
    (g : Growth ν α C) (hl : 1 ≤ l) (hm : 1 ≤ m) (hz : |Stair.multiplier ν m l z| ≤ 2)
    (hn : 1499 ≤ n) (hnb : n < width m) (hi : i ∈ box m)
    (hr : gap 0 i + (n+1)/100 ≤ m)
    (hg : Continuous G) (hg' : DependsOn G (box l : Set Site)) (h₁ : ∀ σ, |G σ| ≤ 1)
    (hG : ∀ R, l ≤ R → prediction G R ≤ M * (leg ν R / leg ν l))
    (hW : 0 ≤ W) (hw : ∀ j ∈ shell m i n, |w j| ≤ (W/(width m:ℝ)^3)/((n:ℝ)+1))
    (hA : 0 ≤ A) (hcount : (∑ j ∈ shell m i n, ∑ k ∈ shell m i n,
      (((gap j k:ℝ)+1)^2)⁻¹) ≤ A*((n:ℝ)+1)^4) :
    |z| * (∫ σ, |cell l (visible l n F) i σ| * |band l m i n w z G σ|
      ∂(freeCube (reference (combine m l))).toMeasure) ≤
      H * ((H + pairRate C H M * A) * Real.sqrt (rate C) * W * d * factor α n / width m) := by
  have hL : 1 ≤ combine m l := by unfold combine; omega
  have hD : translated (center 0 l i) (box (wallRadius l n)) ⊆ box (combine m l) :=
    (room hl hr).trans (Cut.box_subset (Nat.sub_le _ _))
  have hF := visible_continuous l n h.continuous
  have hF' := h.visible_support hl hn
  have he := outer hH hp hL ((cell_continuous l hF i).mul (band_continuous l m i n w z hg)) (by
    intro σ τ hh
    exact congrArg₂ (· * ·) (shift_dependsOn hF' _ (fun x hx => hh x (hD hx)))
      (band_support hg' hh))
  simp only [Pi.mul_apply,abs_mul] at he
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  have hd := (integral_nonneg fun _ => abs_nonneg _).trans h.mean
  exact mul_le_mul_of_nonneg_left (far_band hH hp g hl hm hz (by omega) hnb hi
    hF hF' hd (h.visible_mean hl hn) hg hg' h₁ hG hW hw hA hcount) hH.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
