module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Basic.Real.Basic

/-! Synchronize a left and a right invariant frame. The inverse is
taken in the full series ring, before any stationary specialization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Module MvPowerSeries
open scoped Matrix

variable {σ ι : Type} [Fintype σ] [DecidableEq σ]
    {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

def overlap (D : σ → E →ₗ[R] R) (V : σ → E) : Matrix σ σ R :=
  Matrix.of fun i j => D i (V j)

variable {V : σ → E} {D : σ → E →ₗ[R] R} {L H : Matrix σ σ R} {T : Module.End R E}

omit [DecidableEq σ] in
theorem intertwine (hv : ∀ j, T (V j) = V j + ∑ i, L i j • V i)
    (hd : ∀ i x, D i (T x) = D i x + ∑ k, H i k * D k x) :
    overlap D V * L = H * overlap D V := by
  ext i j
  have h := hd i (V j)
  rw [hv,map_add,map_sum,add_right_inj] at h
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

theorem align {B : Matrix σ σ R} (hb : B * overlap D V = 1) (hb' : overlap D V * B = 1)
    (hv : ∀ j, T (V j) = V j + ∑ i, L i j • V i)
    (hd : ∀ i x, D i (T x) = D i x + ∑ k, H i k * D k x) :
    let Q := fun i => ∑ k, B i k • D k
    (∀ i j, Q i (V j) = if i = j then 1 else 0) ∧
    ∀ i x, Q i (T x) = Q i x + ∑ k, L i k * Q k x := by
  intro Q
  have hB : B * H = L * B := by
    rw [← one_mul L,← hb,mul_assoc B,intertwine hv hd,mul_assoc B,
      mul_assoc H,hb',mul_one]
  have hq (x : E) : (fun i => Q i x) = B *ᵥ (fun i => D i x) := by
    funext i
    simp only [Q,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rfl
  constructor
  · intro i j
    refine (congrFun (hq (V j)) i).trans ?_
    have h := congrFun (congrFun hb i) j
    rw [Matrix.one_apply] at h
    exact h
  intro i x
  have he : (fun i => D i (T x)) = (fun i => D i x) + H *ᵥ (fun k => D k x) :=
    funext fun j => hd j x
  have ht := hq (T x)
  rw [he,Matrix.mulVec_add,Matrix.mulVec_mulVec,hB,← Matrix.mulVec_mulVec,← hq] at ht
  exact congrFun ht i

variable {S : Matrix σ σ (MvPowerSeries ι ℝ)}

theorem inverse_of_constant
    (h : constantCoeff.mapMatrix S = 1) :
    ∃ B : Matrix σ σ (MvPowerSeries ι ℝ), B * S = 1 ∧ S * B = 1 ∧ constantCoeff.mapMatrix B = 1 := by
  have hd : constantCoeff S.det = 1 := by
    rw [RingHom.map_det,h,Matrix.det_one]
  have hu : IsUnit S.det := isUnit_iff_constantCoeff.mpr (by rw [hd]; exact isUnit_one)
  refine ⟨S⁻¹,S.nonsing_inv_mul hu,S.mul_nonsing_inv hu,?_⟩
  have hm := congrArg constantCoeff.mapMatrix (S.mul_nonsing_inv hu)
  rwa [map_mul,h,one_mul,map_one] at hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
