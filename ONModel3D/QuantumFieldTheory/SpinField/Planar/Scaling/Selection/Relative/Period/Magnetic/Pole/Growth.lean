module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Decay

/-! A damped power of the period inverse is weakly bounded in each formal coefficient. Finite observations and exponentially decaying kernels preserve this control. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Module Matrix
open Letter.Period.Magnetic.Germ (WeakBound)
open scoped Classical

variable {ι σ τ J : Type} [CommRing J] [Algebra ℝ J]
    {ρ : J →ₐ[ℝ] ℝ} {M : ℕ}

def Grows (x : ℕ → J) : Prop := WeakBound (fun n => (1/2:ℝ)^n • x n)

theorem Grows.mul (a : J) {x : ℕ → J} (h : Grows x) : Grows (fun n => a * x n) := by
  intro μ
  obtain ⟨C,hC⟩ := h (μ.comp (LinearMap.mulLeft ℝ a))
  exact ⟨C,fun n => by change |μ ((1/2:ℝ)^n • (a * x n))| ≤ C; rw [← _root_.mul_smul_comm]; exact hC n⟩

variable [Fintype τ]

theorem grows_power [DecidableEq τ]
    (hρ : (RingHom.ker ρ.toRingHom)^M = ⊥)
    {A : Matrix τ τ J} (hA : A.map ρ = 1) (v : τ → J) (i : τ) :
    Grows (fun k => ((A^(k+1)) *ᵥ v) i) := by
  let U := A - 1
  have hu (i j) : U i j ∈ RingHom.ker ρ.toRingHom := by
    have he : ρ.toRingHom.mapMatrix U = 0 := by
      change ρ.toRingHom.mapMatrix A = 1 at hA
      rw [show U = A - 1 from rfl,map_sub,hA,map_one,sub_self]
    exact congrFun (congrFun he i) j
  refine Short.perturbed hρ (D := fun i j => U i j) hu
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (x := fun k i => (1/2:ℝ)^k • ((A^(k+1)) *ᵥ v) i) (fun k j => ?_) i
  have he : (A^(k+1+1)) *ᵥ v =
      (A^(k+1)) *ᵥ v + U *ᵥ ((A^(k+1)) *ᵥ v) := by
    rw [show U = A - 1 from rfl,Matrix.sub_mulVec,one_mulVec,add_comm (_ *ᵥ v),sub_add_cancel,Matrix.mulVec_mulVec,pow_succ']
  rw [he,Pi.add_apply,pow_succ' (1/2:ℝ),← smul_smul,smul_add]
  simp only [_root_.mul_smul_comm,← Finset.smul_sum]
  rfl

theorem grows_mat {x : ℕ → τ → J} (h : ∀ j, Grows (fun n => x n j))
    (X : Matrix ι τ J) (i : ι) : Grows (fun n => (X *ᵥ x n) i) := by
  simp only [Grows,Matrix.mulVec,dotProduct,Finset.smul_sum]
  exact Short.weak_sum fun j _ => (h j).mul (X i j)

variable [FiniteDimensional ℝ J] [Fintype ι]

theorem Decays.tail {K : ℕ → Matrix σ ι J} (hK : Decays K)
    {x : ℕ → ι → J} (h : ∀ j, Grows (fun n => x n j))
    (μ : Dual ℝ J) (i : σ) :
    Uniform (fun n k => μ ((K (k+n) *ᵥ x k) i)) := by
  let b := finBasis ℝ J
  simp only [Matrix.mulVec,dotProduct,map_sum]
  refine uniform_sum (f := fun j n k => μ (K (k+n) i j * x k j)) ?_
  intro j
  have he (u v : J) : μ (u * v) = ∑ l, b.coord l u * μ (b l * v) := by
    conv_lhs => rw [← b.sum_repr u,sum_mul,map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc,map_smul,smul_eq_mul]
    rfl
  rw [show (fun n k => μ (K (k+n) i j * x k j)) =
    fun n k => ∑ l, b.coord l (K (k+n) i j) * μ (b l * x k j) from
      funext fun _ => funext fun _ => he _ _]
  refine uniform_sum (f := fun l n k => b.coord l (K (k+n) i j) * μ (b l * x k j)) ?_
  intro l
  refine uniform_mul (a := fun n => b.coord l (K n i j)) (b := fun k => μ (b l * x k j))
    (hK i j (b.coord l)) ?_
  obtain ⟨C,hC⟩ := ((h j).mul (b l)) μ
  exact ⟨C,fun k => by simpa only [map_smul,smul_eq_mul] using hC k⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
