module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Mesh

/-! After changing magnetic units on the outer endpoint, the genuine
row pairing converges to the radial kernel at every fixed wall depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Fixed.Construction.Visible.Endpoint (outerWidth centers pairing)
open Stress.Insertion.Radial (Word energy)
open Infrared.Endpoint (unit unit_val)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {Δ : ℝ}

theorem read (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing) (Δ : ℝ)
    (p : ℕ+) (n : ℕ) (x y : Word) :
    (((256:ℝ)^n)^Δ)^x.length *
      ((Real.sqrt 2*z.val)^(x.length+y.length) *
        spinMoment ν (Fin.append x.label y.label) (joint p n x y)) =
    ∫ σ, Visible.Endpoint.inner (fun _ => unit z Δ 0) p y σ *
      Visible.Endpoint.outer (fun _ => unit z Δ n) (outerWidth p n) x σ ∂ν.toMeasure := by
  rw [spinMoment,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have hp : (∏ j, (σ (joint p n x y j)).val (Fin.append x.label y.label j)) =
      (∏ i, (σ (centers (outerWidth p n) ((256:ℝ) • x.outer) i)).val (x.label i)) *
      ∏ i, (σ (centers p y.point i)).val (y.label i) := by
    rw [joint,Fin.prod_univ_add]
    apply congrArg₂ (· * ·)
    · refine Finset.prod_congr rfl fun i _ => ?_
      erw [Fin.append_left,Fin.append_left]
    refine Finset.prod_congr rfl fun i _ => ?_
    erw [Fin.append_right,Fin.append_right]
  dsimp only [Visible.Endpoint.inner,Visible.Endpoint.outer,Visible.Endpoint.raw]
  erw [hp]
  simp only [unit_val,pow_zero,Real.one_rpow,mul_one,
    mul_pow,pow_add]
  ring

theorem normalization (Δ : ℝ) (n m k : ℕ) :
    (((256:ℝ)^n)^Δ)^m * ((256:ℝ)^n)^(-((m+k:ℕ):ℝ)*Δ) =
      energy Δ k ((1/256:ℝ)^n) := by
  have ht : 0 < (256:ℝ)^n := by positivity
  rw [energy,one_div,inv_pow,Real.inv_rpow ht.le,inv_pow,
    neg_mul,Real.rpow_neg ht.le,mul_comm ((m+k:ℕ):ℝ),Real.rpow_mul ht.le,
    Real.rpow_natCast,pow_add,mul_inv,← mul_assoc,
    mul_inv_cancel₀ (pow_pos (Real.rpow_pos_of_pos ht Δ) m).ne',one_mul]

theorem pairing_limit (hS : IsRawField S) (h : Reheat.Realization S b a z P)
    (hc : Conformal (Reheat.componentKernel P) Δ) (n : ℕ) (x y : Word) :
    Tendsto (fun i => ∫ σ, Visible.Endpoint.inner (fun _ => unit (z i) Δ 0) (width (a i)) y σ *
      Visible.Endpoint.outer (fun _ => unit (z i) Δ n) (outerWidth (width (a i)) n) x σ
        ∂(XY.freeState (b i)).toMeasure) atTop
        (𝓝 (pairing (Reheat.componentKernel P) Δ n x y)) := by
  have ht : 0 < (256:ℝ)^n := by positivity
  let l := Fin.append x.label y.label
  have hi : Function.Injective (((256:ℝ)^n) • points n x y) :=
    (smul_right_injective (Point 2) ht.ne').comp (distinct n x y)
  have hh := (h.moving_component (x := fun i => joint (width (a i)) n x y)
    hS l hi (positions h.fine n x y)).const_mul ((((256:ℝ)^n)^Δ)^x.length)
  have he := (hc _ l _ (distinct n x y)).1 1 0 _ (by simp) ht
  simp only [Matrix.one_mulVec,add_zero] at he
  change Reheat.componentKernel P _ l (((256:ℝ)^n) • points n x y) = _ at he
  rw [he,← mul_assoc,normalization] at hh
  exact hh.congr fun i => read (XY.freeState (b i)) (z i) Δ (width (a i)) n x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end
