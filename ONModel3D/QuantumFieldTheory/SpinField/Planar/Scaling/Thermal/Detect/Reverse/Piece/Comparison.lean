module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparison of a local deletion with a test inside a separate cut, in
a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Piece
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open Detect.Door
open Critical.Cut (crossing)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D J K : Finset LatticeBond}
  {A B S I : Finset Site} {F G : Observable} {M δ : ℝ} {v : Observable} {Λ X : Finset Site}

theorem Ratio.variation (h : Ratio β ν D K I S v)
    (hδ : 0 ≤ δ) (hl : ∀ᵐ σ ∂ν.toMeasure, 1 - δ ≤ v σ)
    (hu : cut β ν (D ∪ J) v ≤ 1 + δ) :
    cut β ν (D ∪ J) (fun σ => |v σ - 1|) ≤ 3 * δ := by
  have hm : ∀ᵐ σ ∂ν.toMeasure, |v σ - 1| ≤ v σ + (2 * δ - 1) := by
    filter_upwards [hl] with σ hσ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine (cut_mono _ (F := fun σ => |v σ - 1|) (G := fun σ => v σ + (2 * δ - 1))
    (h.cont.sub continuous_const).abs (h.cont.add continuous_const) hm).trans ?_
  rw [cut_add ν _ h.cont continuous_const, cut_const]
  linarith

theorem Ratio.test (h : Ratio β ν D K I S v)
    (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ) (he : Exterior I F) :
    |cut β ν (D ∪ K) F - cut β ν D F| ≤ cut β ν D (fun σ => F σ * |v σ - 1|) := by
  rw [h.identity _ hf he, ← cut_sub ν D (hf.fun_mul h.cont) hf]
  unfold cut
  refine abs_integral_le_integral_abs.trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [← mul_sub_one, abs_mul, abs_mul, abs_of_nonneg (hp σ), abs_of_pos (factor_pos _ _ σ)]

/-- Conditional comparison using three ordinary marginal bounds. -/
theorem compare (hν : Row β ν)
    (hd : Disjoint D K) (hK : ∀ e ∈ K, e.1 ∈ I ∧ target e ∈ I)
    (hS : S = neighborhood I \ I)
    (hi : Disjoint (I ∪ S) Λ) (ha : Disjoint I A)
    (ho : ∀ e ∈ D ∪ K, e.1 ∉ Λ ∧ target e ∉ Λ)
    (hj : ∀ e ∈ crossing Λ, e.1 ∈ A ∧ target e ∈ A)
    (hm : 0 ≤ M) (hδ : 0 ≤ δ)
    (h₁ : Controls β ν D (crossing Λ) (X ∪ S) M)
    (h₂ : Controls β ν D K S (1 + δ))
    (h₃ : Controls β ν (D ∪ crossing Λ) K A (1 + δ))
    (hx : X ⊆ Λ) (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hs : DependsOn F (X : Set Site)) :
    |cut β ν (D ∪ K) F - cut β ν D F| ≤
      3 * M * δ * ∫ σ, F σ ∂(volumeLaw β Λ 0 (exterior 0)).toMeasure := by
  obtain ⟨v, hv⟩ := exists_ratio hν hd hK
  rw [← hS] at hv
  have hi' : Disjoint I S := hS.symm ▸ Finset.disjoint_sdiff
  have hL := hv.lower hi' h₂ hδ
  have hU := hv.upper (disjoint_crossing ho) hj ha h₃
  have hV := hv.variation hδ hL hU

  let G : Observable := fun σ => |v σ - 1|
  have hg : Continuous G := (hv.cont.sub continuous_const).abs
  have hgs : DependsOn G (S : Set Site) := by
    intro σ τ he
    unfold G
    rw [hv.support he]
  have hfs := hs.mono (Finset.coe_subset.mpr hx)
  have hF : Exterior I F := Exterior.of_support (Disjoint.mono_left Finset.subset_union_left hi) hfs
  have hG : Exterior Λ G := Exterior.of_support
    (Disjoint.mono_right Finset.subset_union_right hi.symm) hgs
  have hd' : DependsOn (fun σ => F σ * G σ) (↑(X ∪ S) : Set Site) :=
    fun _ _ he => congrArg₂ (· * ·) (hs (fun i hi => he i (Finset.mem_union_left _ hi)))
      (hgs (fun i hi => he i (Finset.mem_union_right _ hi)))
  have h₄ := h₁ _ (hf.fun_mul hg) (fun σ => mul_nonneg (hp σ) (abs_nonneg _)) hd'
  rw [split hν (fun e he => ho e (Finset.mem_union_left _ he)) hf hfs hg hG] at h₄
  refine ((hv.test hf hp hF).trans h₄).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hV (integral_nonneg hp)) hm).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece
end
