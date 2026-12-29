module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Column

/-! Absolute signed mass dominates each marked mean. The local
reference estimate transfers to the parent reference cube at each
translated child, with the same factor from the wall comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open Critical MeasureTheory StatisticalMechanics
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (center width)
open Thermal.Exclusion.Wall.Prediction (Pin)
local notation "Ω" => SpinConfiguration 2

theorem rows_continuous {A : Type} {l m : ℕ} {V : Ω → A → ℝ}
    (hv : ∀ a, Continuous (fun σ => V σ a)) (j : ↥(box m)) (a : A) :
    Continuous (fun σ => rows l m V σ j a) :=
  (hv a).comp (continuous_shift (center 0 l j.val))

theorem rows_zero {A : Type} [Fintype A] {l m : ℕ} {V : Ω → A → ℝ}
    (hv : ∀ σ, ∑ a, V σ a = 0) (σ : Ω) (j : ↥(box m)) :
    ∑ a, rows l m V σ j a = 0 :=
  hv (StatisticalMechanics.shift (center 0 l j.val) σ)

theorem marker_mean {A : Type} [Fintype A] {l : ℕ} {d : ℝ}
    (V : Ω → A × Tag.Bits → ℝ) (hv : ∀ a, Continuous (fun σ => V σ a))
    (hd : (∫ σ, ∑ a, |V σ a| ∂(freeCube (reference l)).toMeasure) ≤ d) (i : Fin 2) :
    (∫ σ, |marker V i σ| ∂(freeCube (reference l)).toMeasure) ≤ d := by
  have hc : Continuous (fun σ => ∑ a, |V σ a|) :=
    continuous_finsetSum _ fun a _ => (hv a).abs
  have hpoint (σ : Ω) : |marker V i σ| ≤ ∑ a, |V σ a| := by
    unfold marker
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [abs_mul,Tag.abs_mark,mul_one]
  exact (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall hpoint)).trans hd

theorem row_mean {A : Type} [Fintype A] {l m : ℕ} {H d : ℝ} {V : Ω → A → ℝ}
    (hH : 0 < H) (hp : Pin H) (hm : 1 ≤ m) (hv : ∀ a, Continuous (fun σ => V σ a))
    (hs : ∀ a, DependsOn (fun σ => V σ a) (box l : Set Site))
    (hd : (∫ σ, ∑ a, |V σ a| ∂(freeCube (reference l)).toMeasure) ≤ d)
    (j : ↥(box m)) :
    (∫ σ, ∑ a, |rows l m V σ j a| ∂(freeCube (reference (combine m l))).toMeasure) ≤ H*d := by
  let F : Observable := fun σ => ∑ a, |V σ a|
  have hF : Continuous F := continuous_finsetSum _ fun a _ => (hv a).abs
  have hloc : DependsOn F (box l : Set Site) := by
    intro σ τ hστ
    exact Finset.sum_congr rfl fun a _ => congrArg abs (hs a hστ)
  have hl : l ≤ reference l := by unfold reference width; omega
  have hloc' := hloc.mono (Finset.coe_subset.mpr (Cut.box_subset hl))
  have habs (σ : Ω) : |F σ| = F σ := abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hmean := finite_one hH hp (by unfold reference width; omega : 1 ≤ reference l)
    (IsBoundedObservable.of_continuous hF) hloc' (child_box l hm j.property (.inl le_rfl))
  simp only [habs] at hmean
  exact hmean.trans (mul_le_mul_of_nonneg_left hd hH.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
