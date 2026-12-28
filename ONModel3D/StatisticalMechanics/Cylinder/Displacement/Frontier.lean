module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Cancel

/-! A conditional prediction from outside the source reads only the facing boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

open LayerBridge.Capacity (mean_add mean_sub mean_const_mul mean_mono mean_const
  mean_le abs_mean_le)

open Stiffness.Predict (given continuous_given overlap given_dependsOn overlap_mono
  overlap_eq overlap_diff)
variable {S T : Finset V}

theorem given_frontier (hs : ∀ i j, J i j = J j i)
    (hF : DependsOn F (A : Set V)) (hA : Disjoint A S) :
    DependsOn (given J H S F) (Predict.frontier J S : Set V) := by
  intro σ τ he
  have hr : Markov.rest J H S (Markov.vectors σ) = Markov.rest J H S (Markov.vectors τ) := by
    funext x
    by_cases hx : x ∈ S
    · simp [Markov.rest,hx]
    simp only [Markov.rest,ite_eq_right hx,Markov.vectors]
    refine congrArg (H x + ·) <| Finset.sum_congr rfl fun y hy => ?_
    by_cases hj : J x y = 0
    · rw [hj,zero_smul,zero_smul]
    have hy' : y ∈ Predict.frontier J S :=
      Finset.mem_filter.mpr ⟨hy,x,hx,by rwa [hs]⟩
    rw [he y hy']
  rw [Predict.given_eq_mean hs, Predict.given_eq_mean hs,hr]
  refine congrArg (mean _) (funext fun η => hF fun x hx => ?_)
  simp only [LayerBridge.Capacity.splice, ite_eq_right (Finset.disjoint_left.mp hA hx)]

theorem given_bound (hs : ∀ i j, J i j = J j i) (H : V → SpinSpace N) (S : Finset V)
    (hF : Continuous F) (hc : ∀ σ, |F σ| ≤ C) (σ : V → Spin N) :
    |given J H S F σ| ≤ C := by
  rw [Predict.given_eq_mean hs]
  exact abs_mean_le (Markov.continuous_spins _ _) (hF.comp (Markov.continuous_splice S |>.comp
    (continuous_id.prodMk continuous_const))) (fun _ => hc _)

def variance (J : V → V → ℝ) (H : V → SpinSpace N) (F : (V → Spin N) → ℝ) (S : Finset V) :=
  overlap J H S F F

theorem variance_mono (J : V → V → ℝ) (H : V → SpinSpace N) (hF : Continuous F) :
    Monotone (variance J H F) := fun _ _ h => overlap_mono hF h

theorem variance_nonneg (J : V → V → ℝ) (H : V → SpinSpace N) (hF : Continuous F)
    (S : Finset V) : 0 ≤ variance J H F S := by
  have hc := continuous_given (J := J) (h := H) S hF
  exact (mean_const (Markov.continuous_spins J H) 0).symm.trans_le
    (mean_mono (Markov.continuous_spins J H) continuous_const (hc.fun_mul hc)
      (fun _ => mul_self_nonneg _))

theorem variance_bound (hs : ∀ i j, J i j = J j i) (H : V → SpinSpace N) (S : Finset V)
    (hF : Continuous F) (hc : ∀ σ, |F σ| ≤ C) : variance J H F S ≤ C^2 := by
  have ht := continuous_given (J := J) (h := H) S hF
  refine mean_le (Markov.continuous_spins J H) (ht.fun_mul ht) fun σ => ?_
  rw [← pow_two,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (given_bound hs H S hF hc σ) _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
