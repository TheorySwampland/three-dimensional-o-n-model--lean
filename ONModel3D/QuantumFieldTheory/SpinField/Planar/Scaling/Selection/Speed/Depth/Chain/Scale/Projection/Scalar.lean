module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Reading

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Thermal.Exclusion.Wall.Prediction (Pin)
open UniqueCFT.Report (Law)

variable {l m : ℕ} {H : ℝ} {B : Observable}

/-- An exterior factor of absolute value at most one only incurs the
projected size of the child observable. -/
theorem scalar_exterior (hH : 0 < H) (haw : Pin H) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (j : ↥(box m)) (hB : Continuous B) (hloc : DependsOn B (box l : Set Site))
    {F : Observable} (hF : Continuous F) (hs : DependsOn F ((Block.tile 0 l j.val : Set Site)ᶜ))
    (hf : ∀ σ, |F σ| ≤ 1) :
    Gain.projected (combine m l) ((B ∘ StatisticalMechanics.shift (Block.center 0 l j.val)) * F) ≤
      H * Gain.projected l B := by
  let c := Block.center 0 l j.val
  let W := gibbsAverage (box (l-1)) B
  have hW : Continuous W := Recovery.Layer.Match.continuous_wall betaChi _ hB
  have hWs : Continuous (W ∘ StatisticalMechanics.shift c) := hW.comp (continuous_shift c)
  have hparent : 1 ≤ combine m l := by unfold combine; omega
  have href : l ≤ reference l := by unfold reference width; omega
  have hloc' : DependsOn W (box (reference l) : Set Site) :=
    (wall_dependsOn hl hB.measurable hloc).mono
      (Finset.coe_subset.mpr (Finset.sdiff_subset.trans (Cut.box_subset href)))
  have he : Gain.projected (combine m l) ((B ∘ StatisticalMechanics.shift c) * F) =
      Gain.projected (combine m l) ((W ∘ StatisticalMechanics.shift c) * F) := by
    unfold Gain.projected
    rw [child l m hl j hB hF hs]
  rw [he]
  calc
    _ ≤ ∫ σ, |((W ∘ StatisticalMechanics.shift c) * F) σ|
        ∂(freeCube (reference (combine m l))).toMeasure :=
      Gain.projected_le hparent (hWs.mul hF)
    _ ≤ ∫ σ, |W (StatisticalMechanics.shift c σ)|
        ∂(freeCube (reference (combine m l))).toMeasure := by
      refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        (hWs.abs.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall fun σ => ?_)
      change |W (StatisticalMechanics.shift c σ) * F σ| ≤ |W (StatisticalMechanics.shift c σ)|
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf σ)
    _ ≤ _ := finite_one hH haw (hl.trans href) (.of_continuous hW) hloc'
      (child_box l hm j.property (.inl le_rfl))

variable {A : Type} [Fintype A] (K : Site → Word A m → Law A)

theorem scalar (hH : 0 < H) (haw : Pin H) (hl : 1 ≤ l) (hm : 1 ≤ m)
    {P : Sensor A 0 l} (hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a))
    (hB : Continuous B) (hloc : DependsOn B (box l : Set Site)) (j : ↥(box m)) (b a : A) :
    Gain.projected (combine m l)
      ((B ∘ StatisticalMechanics.shift (Block.center 0 l j.val)) * factor K P j b a) ≤
      H * Gain.projected l B :=
  scalar_exterior hH haw hl hm j hB hloc (factor_continuous K hp j b a)
    (factor_outside K P j b a) (factor_bound K P j b a)

theorem scalar_average (hH : 0 < H) (haw : Pin H) (hl : 1 ≤ l) (hm : 1 ≤ m)
    {P : Sensor A 0 l} (hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a))
    (hB : Continuous B) (hloc : DependsOn B (box l : Set Site)) (j : ↥(box m)) (a : A) :
    Gain.projected (combine m l) ((B ∘ StatisticalMechanics.shift (Block.center 0 l j.val)) *
      (fun σ => (∑ b, factor K P j b a σ) / Fintype.card A)) ≤ H * Gain.projected l B := by
  have hcard : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  refine scalar_exterior hH haw hl hm j hB hloc
    ((continuous_finsetSum _ fun b _ => factor_continuous K hp j b a).div_const _) ?_ ?_
  · intro σ τ he
    exact congrArg (· / (Fintype.card A : ℝ))
      (Finset.sum_congr rfl fun b _ => factor_outside K P j b a he)
  · intro σ
    rw [abs_div, abs_of_pos hcard, div_le_iff₀ hcard, one_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ =>
      factor_bound K P j b a σ).trans_eq (by simp))

theorem scalar_mean (hH : 0 < H) (haw : Pin H) (hl : 1 ≤ l) (hm : 1 ≤ m)
    {P : Sensor A 0 l} (hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a))
    (hB : Continuous B) (hloc : DependsOn B (box l : Set Site)) (j : ↥(box m)) (a : A) :
    (∑ b, Gain.projected (combine m l)
      ((B ∘ StatisticalMechanics.shift (Block.center 0 l j.val)) * factor K P j b a)) /
      (Fintype.card A : ℝ) ≤ H * Gain.projected l B := by
  have hcard : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  apply (div_le_iff₀ hcard).mpr
  refine (Finset.sum_le_sum fun b _ => scalar K hH haw hl hm hp hB hloc j b a).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
