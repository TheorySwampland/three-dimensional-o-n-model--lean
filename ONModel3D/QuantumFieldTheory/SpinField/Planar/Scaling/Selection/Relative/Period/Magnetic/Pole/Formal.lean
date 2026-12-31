module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Scalar

/-! The real uniqueness theorem survives a nilpotent extension when each continuous scalar test reads the formal recurrence with vanishing error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Module Matrix
open Network.Flow.Cut (past)
open scoped Classical

variable {ι σ J : Type} [Fintype ι] [Fintype σ] [CommRing J] [Algebra ℝ J]
    (ρ : J →ₐ[ℝ] ℝ) {p : ℕ}

def realMatrix (A : Matrix σ ι J) : (ι → ℝ) →L[ℝ] σ → ℝ :=
  LinearMap.toContinuousLinearMap (A.map ρ).mulVecLin

variable {a : J} {y : ℕ → ι → J} (μ : Dual ℝ J)

omit [Fintype ι] in
theorem delta_map (d : ℕ) (p : ℕ) :
    ((delta p)^[d] (fun n i => μ (a * y n i))) =
      fun n i => μ (a * ((delta p)^[d] y) n i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    funext n i
    simp only [delta,Pi.sub_apply,mul_sub,map_sub]

variable (ha : ∀ n i, ∀ r ∈ RingHom.ker ρ.toRingHom, r * (a * y n i) = 0)

include ha in
theorem scalar_history (A : ℕ → Matrix σ ι J) (n : ℕ) (i : σ) :
    μ (a * history A y n i) = past (fun j => realMatrix ρ (A j))
      (fun k l => μ (a * y k l)) n i := by
  simp only [history,past,Finset.sum_apply,Finset.mul_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => map_matrix ρ (ha (n-1-j)) μ (A j) i

include ha in
theorem scalar_solution {A : ℕ → Matrix ι ι J} (h : Solves A y y) :
    let w := fun k l => μ (a * y k l)
    Near (past (fun j => realMatrix ρ (A j)) w) w := by
  intro w
  refine tendsto_pi_nhds.mpr fun i => ?_
  have he := h i (μ.comp (LinearMap.mulLeft ℝ a))
  change Tendsto (fun n => μ (a * history A y n i) - μ (a * y n i)) atTop (𝓝 0) at he
  simp only [scalar_history ρ μ ha] at he
  exact he

theorem formal_unique {N : ℕ} (hn : (RingHom.ker ρ.toRingHom)^N = ⊥)
    {A : ℕ → Matrix ι ι J} {P : Matrix σ ι J}
    (hs : Simple (fun j => realMatrix ρ (A j)) (realMatrix ρ P) p)
    {d : ℕ} (hy : (delta p)^[d] y = 0) (hz : P *ᵥ y 0 = 0) (h : Solves A y y) : y = 0 := by
  suffices hh : (fun w : ℕ × ι => y w.1 w.2) = 0 from
    funext fun n => funext fun i => congrFun hh (n,i)
  apply nil_induction ρ hn
  intro a ha w μ
  have he (n i) := ha (n,i)
  have hl := hs (fun n i => μ (a * y n i)) d
  refine congrFun (congrFun (hl ?_ ?_ (scalar_solution ρ μ he h)) w.1) w.2
  · rw [delta_map,hy]
    funext n i
    simp
  funext i
  refine (map_matrix ρ (he 0) μ P i).symm.trans ?_
  rw [hz,Pi.zero_apply,mul_zero,map_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
