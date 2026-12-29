module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Gram
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Compression to the first real component implements multiplication
by a cosine. The two terms correspond to the original and conjugate
charges of the incoming word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

def Sheet.value (a : Sheet) (K : Kernel 2) (Δ : ℝ) : Magnetic K Δ :=
  part K Δ a Complex.re

theorem Sheet.value_eq (a : Sheet) (K : Kernel 2) (Δ : ℝ) :
    a.value K Δ = a.mass Δ • cosine K Δ a.z a.q :=
  part_eq K Δ a

def Acts (P : Slice s) (T : Magnetic K Δ →L[ℝ] Magnetic K Δ) : Prop :=
  ∀ a : Sheet, T (a.value K Δ) =
    (1/2 : ℝ) • ((P.push a).value K Δ + (P.push a.conjugate).value K Δ)

private def embed (K : Kernel 2) (Δ : ℝ) : Magnetic K Δ →ₗ[ℝ] ComplexSpace K Δ where
  toFun x := WithLp.toLp 2 (x,0)
  map_add' x y := by simp [← WithLp.toLp_add]
  map_smul' r x := by simp [← WithLp.toLp_smul]

private theorem embed_norm (x : Magnetic K Δ) : ‖embed K Δ x‖ = ‖x‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (embed K Δ x)
  change _ = ‖x‖^2 + ‖(0 : Magnetic K Δ)‖^2 at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using h)

private theorem embed_value (K : Kernel 2) (Δ : ℝ) (a : Sheet) :
    embed K Δ (a.value K Δ) =
      (1/2 : ℝ) • (signed K Δ a + signed K Δ a.conjugate) := by
  rw [signed_conjugate,signed]
  apply WithLp.ofLp_injective 2
  change (a.value K Δ,(0 : Magnetic K Δ)) =
    (1/2 : ℝ) • ((a.value K Δ,part K Δ a Complex.im) +
      (a.value K Δ,-part K Δ a Complex.im))
  ext <;> simp [← two_smul ℝ,smul_smul]

theorem compress {L : ℝ} (hL : 0 < L) (P : Slice s)
    (T : ComplexSpace K Δ →L[ℝ] ComplexSpace K Δ) (hT : ‖T‖ ≤ L)
    (hv : ∀ a : Sheet, T (signed K Δ a) = signed K Δ (P.push a)) :
    ∃ A : Magnetic K Δ →L[ℝ] Magnetic K Δ, ‖A‖ ≤ L ∧ Acts P A := by
  let A : Magnetic K Δ →ₗ[ℝ] Magnetic K Δ :=
    (WithLp.fstₗ 2 ℝ _ _).comp (T.toLinearMap.comp (embed K Δ))
  have h (x) : ‖A x‖ ≤ L * ‖x‖ :=
    (WithLp.norm_fst_le _ (T (embed K Δ x))).trans
      ((T.le_of_opNorm_le hT _).trans_eq (by rw [embed_norm]))
  let B := A.mkContinuous L h
  refine ⟨B,B.opNorm_le_bound hL.le h,fun a => ?_⟩
  change (T (embed K Δ (a.value K Δ))).fst = _
  rw [embed_value,map_smul,map_add,hv,hv,WithLp.smul_fst,WithLp.add_fst]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
