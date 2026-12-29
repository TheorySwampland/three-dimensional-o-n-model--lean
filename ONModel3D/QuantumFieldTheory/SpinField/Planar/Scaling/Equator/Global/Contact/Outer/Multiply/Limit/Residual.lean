module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Plane

/-! A local test reads the squared vacuum error through the finite square-root reduction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Matrix MeasureTheory UniqueCFT.Entropy Loop.Time.Light
open Plane.Bridge (Config)
open scoped Kronecker

def residualRead {I : Type*} [Fintype I] [DecidableEq I] (X : Matrix I I ℂ) :
    Matrix I I ℝ →L[ℝ] ℝ :=
  let Q : Matrix I I ℂ := (1 - X)ᴴ * (1 - X)
  ∑ i : I, ∑ j : I, (Q i j).re •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => I → ℝ) j)

theorem residualRead_apply {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (ρ : Matrix I I ℝ) :
    residualRead X ρ = (((1 - X)ᴴ * (1 - X)) * ρ.map Complex.ofReal).trace.re := by
  let Q : Matrix I I ℂ := (1 - X)ᴴ * (1 - X)
  have htr : (Q * ρ.map Complex.ofReal).trace.re = ∑ i, ∑ j, (Q i j).re * ρ j i := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,Complex.mul_re,
      Matrix.map_apply,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  change residualRead X ρ = (Q * ρ.map Complex.ofReal).trace.re
  rw [htr,residualRead,_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f (j : I) : Matrix I I ℝ →L[ℝ] ℝ := (Q i j).re •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => I → ℝ) j)
  change (∑ j, f j) ρ = _
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

variable {F D : Finset Plane.Bit}
local notation "Pattern" => UniqueCFT.Entropy.Pattern

theorem vacuumAt_residual_sq (ν : ProbabilityMeasure Config) (hF : F ⊆ D)
    (X : Matrix (Pattern F) (Pattern F) ℂ) :
    ‖vacuumAt ν D - Wave.onRegion hF X (vacuumAt ν D)‖ ^ 2 =
      residualRead X (reduction (Plane.data ν) F (D \ F)) := by
  let μ := Plane.data ν
  let A := amplitude μ F (D \ F)
  let M := A.map Complex.ofReal
  let e := Mutual.subsetSplit hF
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  let v := Wave.embed M
  have hv : E v = vacuumAt ν D := by
    ext w
    have hc := cylinder_split_symm
      (hd := disjoint_sdiff_self_right) (hu := Finset.union_sdiff_of_subset hF) (e w).1 (e w).2
    change cylinder (e.symm ((e w).1,(e w).2)) = _ at hc
    rw [Prod.eta,e.symm_apply_apply] at hc
    change (Real.sqrt (μ.toMeasure.real (cylinder (e w).1 ∩ cylinder (e w).2)) : ℂ) =
      (Real.sqrt (μ.toMeasure.real (cylinder w)) : ℂ)
    rw [hc]
  have hX : E.conjStarAlgEquiv (Wave.rows (Pattern (D \ F)) X) = Wave.onRegion hF X :=
    Wave.conjugate_reindex e _
  have hM : M * Mᴴ = (reduction μ F (D \ F)).map Complex.ofReal := by
    change A.map Complex.ofRealHom * (A.map Complex.ofRealHom)ᴴ =
      (A * Aᴴ).map Complex.ofRealHom
    rw [Matrix.map_mul (f := Complex.ofRealHom)]
    congr 1
    ext i j
    simp
  have hsub : v - Wave.rows (Pattern (D \ F)) X v = Wave.embed ((1 - X) * M) := by
    change Wave.embed M - Wave.rows (Pattern (D \ F)) X (Wave.embed M) = _
    rw [Wave.rows_embed,Matrix.sub_mul,Matrix.one_mul]
    rfl
  rw [← hv,← hX,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,E.symm_apply_apply,
    ← map_sub,E.norm_map,hsub,norm_sq_eq_re_inner (𝕜 := ℂ),Wave.inner_embed,
    Lift.pairing,conjTranspose_mul]
  have hh : ((Mᴴ * (1 - X)ᴴ) * ((1 - X) * M)).trace =
      (((1 - X)ᴴ * (1 - X)) * (M * Mᴴ)).trace := by
    rw [show (Mᴴ * (1 - X)ᴴ) * ((1 - X) * M) = Mᴴ * (((1 - X)ᴴ * (1 - X)) * M) by
      simp only [Matrix.mul_assoc], trace_mul_comm Mᴴ]
    simp only [Matrix.mul_assoc]
  rw [hh,hM,residualRead_apply,RCLike.re_to_complex]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
