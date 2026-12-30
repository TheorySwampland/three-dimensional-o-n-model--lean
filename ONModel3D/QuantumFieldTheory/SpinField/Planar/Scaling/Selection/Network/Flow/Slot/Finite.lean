module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Specialize

/-! Finite linear maps over the stationary quotient act by sampling the individual entries of analytic matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ
open scoped Classical

namespace Grid

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]
    (F : ι → MvPowerSeries ι ℝ) (M : ℕ)

local notation "J" => Separated.Quotient F M
local notation "Z" => ι → ℝ

def dot {R : Type} [CommRing R] (c : κ → R) : (κ → R) →ₗ[R] R where
  toFun v := ∑ j, c j * v j
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

def form (L : (Z) → (κ → ℝ) →L[ℝ] ℝ) : (κ → J) →ₗ[J] J :=
  dot (R := J) (fun j : κ => sample F M (fun z => L z (Pi.single j 1)))

theorem form_apply (L : (Z) → (κ → ℝ) →L[ℝ] ℝ) (x : κ → J) :
    form F M L x = ∑ j : κ, sample F M (fun z => L z (Pi.single j 1)) * x j := rfl

def block (A : (Z) → (κ → ℝ) →L[ℝ] τ → ℝ) : (κ → J) →ₗ[J] τ → J :=
  LinearMap.pi fun i => form F M (fun z =>
    (ContinuousLinearMap.proj i : (τ → ℝ) →L[ℝ] ℝ).comp (A z))

omit [Fintype τ] in
theorem block_apply (A : (Z) → (κ → ℝ) →L[ℝ] τ → ℝ) (x : κ → J) (i : τ) :
    block F M A x i = ∑ j : κ, sample F M (fun z => A z (Pi.single j 1) i) * x j :=
  form_apply F M (fun z => (ContinuousLinearMap.proj i : (τ → ℝ) →L[ℝ] ℝ).comp (A z)) x

variable {x : (ι → ℝ) → κ → ℝ} {L : (ι → ℝ) → (κ → ℝ) →L[ℝ] ℝ}
    {A : (ι → ℝ) → (κ → ℝ) →L[ℝ] τ → ℝ}

theorem sample_form : AnalyticAt ℝ L 0 → AnalyticAt ℝ x 0 →
    sample F M (fun z => L z (x z)) = form F M L (vector F M x) := by
  intro hL hx
  have he (z) : L z (x z) = ∑ j : κ, L z (Pi.single j 1) * x z j := by
    have hr : x z = ∑ j : κ, x z j • (Pi.single j (1:ℝ) : κ → ℝ) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hr,map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_smul,smul_eq_mul,mul_comm])
  have h (j) : AnalyticAt ℝ (fun z => L z (Pi.single j 1)) 0 :=
    analytic_apply hL analyticAt_const
  simp only [he,form_apply,vector]
  rw [sample_sum F M (g := fun j z => L z (Pi.single j 1) * x z j)
    (fun j => (h j).mul (index_analytic hx j))]
  exact Finset.sum_congr rfl (fun j _ => sample_mul F M (h j) (index_analytic hx j))

set_option maxHeartbeats 700000 in
theorem sample_block : AnalyticAt ℝ A 0 → AnalyticAt ℝ x 0 →
    vector F M (fun z => A z (x z)) = block F M A (vector F M x) := by
  intro hA hx
  funext i
  let p := (ContinuousLinearMap.proj i : (τ → ℝ) →L[ℝ] ℝ)
  have hp : AnalyticAt ℝ (fun z => p.comp (A z)) 0 :=
    ((ContinuousLinearMap.compL ℝ (κ → ℝ) (τ → ℝ) ℝ p).analyticAt _).comp hA
  exact sample_form F M (L := fun z => p.comp (A z)) (x := x) hp hx

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
