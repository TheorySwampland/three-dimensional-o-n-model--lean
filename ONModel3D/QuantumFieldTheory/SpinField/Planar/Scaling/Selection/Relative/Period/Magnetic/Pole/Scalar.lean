module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Polynomial

/-! An order-by-order criterion for uniqueness of a formal response. Multiplication by an annihilator of the next power reduces each entry to its real coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Module Matrix
open Network.Flow.Cut (past)

variable {ι σ J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J] (ρ : J →ₐ[ℝ] ℝ)
    {p : ℕ}

def history (A : ℕ → Matrix σ ι J) (y : ℕ → ι → J) (n : ℕ) : σ → J :=
  ∑ j ∈ Finset.range n, (A j) *ᵥ y (n-1-j)

def Solves (A : ℕ → Matrix σ ι J) (y : ℕ → ι → J) (v : ℕ → σ → J) : Prop :=
  ∀ i (μ : Dual ℝ J), Near (fun n => μ (history A y n i)) (fun n => μ (v n i))

theorem nil_induction {N : ℕ} (hn : (RingHom.ker ρ.toRingHom)^N = ⊥)
    {E : Type} (y : E → J)
    (h : ∀ a : J, (∀ x : E, ∀ r ∈ RingHom.ker ρ.toRingHom, r * (a * y x) = 0) →
      ∀ x (μ : Dual ℝ J), μ (a * y x) = 0) : y = 0 := by
  let ideal := RingHom.ker ρ.toRingHom
  have hi (d : ℕ) (a : J) (ha : ∀ r ∈ ideal ^ d, r*a = 0) : ∀ x, a * y x = 0 := by
    induction d generalizing a with
    | zero =>
      rw [pow_zero] at ha
      intro x
      exact (mul_comm ..).trans (ha (y x) (by simp))
    | succ d ih =>
      have hh : ∀ x : E, ∀ r ∈ ideal, r * (a * y x) = 0 := by
        intro x r hr
        rw [← mul_assoc]
        refine ih (r*a) (fun z hz => ?_) x
        rw [← mul_assoc]
        exact ha _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hz hr)
      exact fun x => (Module.forall_dual_apply_eq_zero_iff ℝ _).mp (h a hh x)
  have h₀ := hi N 1 (fun r hr => by
    rw [show ideal ^ N = ⊥ from hn,Ideal.mem_bot] at hr
    rw [hr,zero_mul])
  funext x
  simpa only [one_mul,Pi.zero_apply] using h₀ x

theorem map_scalar {a x : J} (h : ∀ r ∈ RingHom.ker ρ.toRingHom, r * (a*x) = 0)
    (μ : Dual ℝ J) (c : J) : μ (a * (c*x)) = ρ c * μ (a*x) := by
  have hc : c - algebraMap ℝ J (ρ c) ∈ RingHom.ker ρ.toRingHom := by
    change ρ _ = 0
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  have he := h _ hc
  rw [sub_mul,sub_eq_zero,← Algebra.smul_def] at he
  rw [mul_left_comm,he,map_smul,smul_eq_mul]

theorem map_matrix {a : J} {x : ι → J}
    (h : ∀ i, ∀ r ∈ RingHom.ker ρ.toRingHom, r * (a*x i) = 0)
    (μ : Dual ℝ J) (C : Matrix σ ι J) (k : σ) :
    μ (a * ((C *ᵥ x) k)) = (C.map ρ *ᵥ fun i => μ (a*x i)) k := by
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,map_sum,Matrix.map_apply]
  exact Finset.sum_congr rfl fun i _ => map_scalar ρ (h i) μ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
