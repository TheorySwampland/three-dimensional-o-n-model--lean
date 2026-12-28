module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Tilt
import Mathlib.Tactic

/-! The conditional derivative differentiates the observable and appends one local score to each cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}

open LayerBridge.Capacity (Changes turn)
open FixedCenter.Large.Projection (ev)
variable {i j : T} {X Y U V : (T → Spin N) → (T → ℤˣ) → ℝ}


def Moves (c : Fin N) (i : T) (X U : (T → Spin N) → (T → ℤˣ) → ℝ) : Prop :=
  ∀ ε, Changes 0 c (Pi.single i 1) (fun σ => X σ ε) (fun σ => U σ ε)

omit [AddCommGroup T] [Fintype T] in
theorem Moves.mul (hx : Moves c i X U) (hy : Moves c i Y V) :
    Moves c i (fun σ ε => X σ ε * Y σ ε) (fun σ ε => U σ ε * Y σ ε + X σ ε * V σ ε) :=
  fun ε t σ => (hx ε t σ).mul (hy ε t σ)

theorem Moves.mean (hx : Moves c i X U) (hc : c ≠ 0) (β : ℝ) (p : Site →+ T) (h : ℝ) :
    Changes 0 c (Pi.single i 1) (fun σ => mean (action β p h) σ (X σ))
      (fun σ => mean (action β p h) σ (U σ) + cov (action β p h) σ (X σ) (score β p h c i σ)) := by
  intro t σ
  let τ := fun z => turn 0 c (Pi.single i 1) z σ
  let W := fun z ε => Real.exp (ev (potential N β p h ε) (τ z))
  let S := score β p h c i (τ t)
  have hd (ε) : HasDerivAt (fun z => W z ε) (S ε * W t ε) t :=
    (changes_potential hc β p h i ε t σ).exp.congr_deriv (mul_comm _ _)
  have hn : HasDerivAt (fun z => ∑ ε, X (τ z) ε * W z ε)
      (∑ ε, (U (τ t) ε * W t ε + X (τ t) ε * (S ε * W t ε))) t :=
    HasDerivAt.fun_sum fun ε _ => (hx ε t σ).mul (hd ε)
  have hz : HasDerivAt (fun z => ∑ ε, W z ε) (∑ ε, S ε * W t ε) t :=
    HasDerivAt.fun_sum fun ε _ => hd ε
  have hpos : 0 < ∑ ε, W t ε := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  simp only [cov, mean_potential]
  refine (hn.div hz hpos.ne').congr_deriv ?_

  change ((∑ ε, (U (τ t) ε * W t ε + X (τ t) ε * (S ε * W t ε))) * (∑ ε, W t ε) -
    (∑ ε, X (τ t) ε * W t ε) * (∑ ε, S ε * W t ε)) / (∑ ε, W t ε) ^ 2 =
    (∑ ε, U (τ t) ε * W t ε) / (∑ ε, W t ε) +
      ((∑ ε, X (τ t) ε * S ε * W t ε) / (∑ ε, W t ε) -
        (∑ ε, X (τ t) ε * W t ε) / (∑ ε, W t ε) *
          ((∑ ε, S ε * W t ε) / (∑ ε, W t ε)))
  simp only [← mul_assoc, sum_add_distrib]
  field_simp
  ring

theorem Moves.cov (hx : Moves c i X U) (hy : Moves c i Y V)
    (hc : c ≠ 0) (β : ℝ) (p : Site →+ T) (h : ℝ) :
    Changes 0 c (Pi.single i 1) (fun σ => cov (action β p h) σ (X σ) (Y σ))
      (fun σ => cov (action β p h) σ (U σ) (Y σ) + cov (action β p h) σ (X σ) (V σ) +
        third (action β p h) σ (X σ) (Y σ) (score β p h c i σ)) := by
  intro t σ
  have hm := (hx.mul hy).mean hc β p h t σ
  have hU := hx.mean hc β p h t σ
  have hV := hy.mean hc β p h t σ
  refine (hm.sub (hU.mul hV)).congr_deriv ?_
  simp only [third, Conditional.cov, mean_add]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
