module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Posterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Part
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Cauchy

/-! Expand the additional shift by posterior means while keeping the zero-field Appell coefficients fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset MeasureTheory Report Deficit.Subspace Table.Partition

variable {J Ω : Type} [DecidableEq J]

theorem wick_product (k : Series J ℝ) (t u : J → ℝ) :
    wick k (fun i => t i - u i) = wick k t * power (fun i => -u i) := by
  have he : single (fun i => -u i) = -single u := by
    ext A
    by_cases ha : #A = 1
    · obtain ⟨a,rfl⟩ := card_eq_one.mp ha
      simp [single,Series.neg_apply]
    · simp [single,Series.neg_apply,ha]
  rw [wick_shift,wick_change _ k t,power_eq,he]
  congr 2
  abel

variable [Fintype J]

theorem shifted_sum (E₀ : (Ω → ℝ) → ℝ) (Q : Site → Ω → ℝ)
    (u : Site → ℝ) (x : J → Site) (σ : Ω) :
    shifted E₀ Q u x σ =
      ∑ S : Finset J, (∏ i ∈ Sᶜ, -u (x i)) * Tensor.appell E₀ Q (select S x) σ := by
  rw [shifted,corrected_eq]
  erw [wick_product (cumul E₀ fun i => Q (x i)) (fun i => Q (x i) σ) (fun i => u (x i)),
    Series.mul_apply,powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [← compl_eq_univ_sdiff,mul_comm]
  refine congrArg _ ?_
  exact (appell_block E₀ Q x S σ).trans
    (appell_equiv E₀ Q S.equivFin.symm (fun a => x a.val) σ).symm

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R l K : ℕ} {D : Finset Site} {P : Protocol ↥D K}
  {G : Record K → SpinConfiguration N → ℝ} {ξ : Record K}

def piece (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (E F : (SpinConfiguration N → ℝ) → ℝ) (S : Finset J) (x : J → Site) :=
  F (appellAt i j ν R (select S x)) * ∏ a ∈ Sᶜ, -E (signalAt i j ν R (x a))

theorem passing_shifted (hq : Regular (signal i j D) ν.toMeasure) (hg : Weight G)
    (E : (SpinConfiguration N → ℝ) → ℝ) :
    let Q := signalAt i j ν R
    let F := passing P (signal i j D) ν.toMeasure l ξ G
    (fun x : J → Site => F (shifted (state ν.toMeasure) Q (fun y => E (Q y)) x)) =
      fun x => ∑ S : Finset J, piece i j ν R E F S x := by
  intro Q F
  funext x
  let c (S : Finset J) := ∏ a ∈ Sᶜ, -E (Q (x a))
  let U (S : Finset J) (σ : SpinConfiguration N) := c S * appellAt i j ν R (select S x) σ
  have hu (S) : Tame (U S) := (Screen.tame_const _).mul (tame_appell _)
  have he : shifted (state ν.toMeasure) Q (fun y => E (Q y)) x =
      fun σ => ∑ S : Finset J, U S σ := funext (shifted_sum _ _ _ x)
  rw [he]
  refine (passing_sum hq hg univ hu).trans (sum_congr rfl fun S _ => ?_)
  exact (passing_smul (c S) (appellAt i j ν R (select S x))).trans (mul_comm _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
