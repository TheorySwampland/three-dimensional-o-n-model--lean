module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact.Periodic
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact.Average
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall.Definition
import ONModel3D.StatisticalMechanics.ExternalField.Decay.Sign
import Mathlib.Tactic.Ring

/-! Both real fields lie on the axis j. Flipping the signs on a changes
only the periodic bond factors. Thus the full weighted sign sum is
nonnegative at each configuration of the internal marks. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact

open LeeYang (bias continuous_bias)
open FixedCenter.Large renaming target → endSite
open FixedCenter.Large.Sign (flip_hidden flip_other)
open FixedCenter.Large.Sign renaming flip → transform
open FixedCenter.Large.Response (tilt exchange_eq continuous_tilt)
open ExternalField.Decay (graphAction graphAction_flip)
open QuantumFieldTheory.SpinField.Critical.Activation (total)
open ShortArm.Flag (bonds axis Bond)

variable {I : Type} [AddCommGroup I] [Fintype I] {N : ℕ+} {a j : Fin N}
  {Λ : Finset Site} {β : ℝ} {p : Site →+ I}

theorem split (haj : a ≠ j) (β : ℝ) (p : Site →+ I) (h b : ℝ) (S : Finset I)
    (σ : I → Spin N) :
    let H := ShortArm.Wall.add (tilt β p j h) j S b
    ∃ c > (0:ℝ), ∀ s : I → ℤˣ,
      Real.exp (H (transform a s σ)) = c * ∏ e, edge β p a (transform a s σ) e := by
  intro H
  let F (τ : I → Spin N) (e : I × Fin 3) := β * ((τ e.1).val a * (τ (endSite p e)).val a)
  have he (τ : I → Spin N) :
      graphAction Prod.fst (endSite p) (fun _ => β) 0 0 τ = FixedCenter.Large.action β p τ := by
    simp only [graphAction,exchange_eq,Pi.zero_apply,zero_mul,sub_zero,Finset.sum_const_zero,add_zero]
  refine ⟨Real.exp (H σ - ∑ e, F σ e),Real.exp_pos _,fun s => ?_⟩
  have hc := graphAction_flip (u := Prod.fst) (v := endSite p) (J := fun _ => β)
    (a := a) (w := 0) (A := 0) (fun _ => rfl) (fun _ => rfl) s σ
  rw [he,he] at hc
  change _ = _ * ∏ e, Real.exp (F (transform a s σ) e)
  rw [← Real.exp_sum, ← Real.exp_add]
  refine congrArg Real.exp ?_
  simp only [H,ShortArm.Wall.add,tilt,total,bias,flip_other _ _ _ haj.symm,hc]
  have hu : (∑ e, F (transform a s σ) e) =
      ∑ e : I × Fin 3, F σ e * (FixedCenter.Large.Sign.unit (s e.1) * FixedCenter.Large.Sign.unit (s (endSite p e))) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [F,flip_hidden]
    ring
  rw [hu]
  unfold F
  ring

variable [DecidableEq I]

theorem marked_nonneg (hβ : 0 ≤ β) (haj : a ≠ j) (hi : Set.InjOn p (Λ : Set Site))
    (h b : ℝ) (S : Finset I) (A : Finset Bond) (u v : I) :
    0 ≤ LeeYang.mean (ShortArm.Wall.add (tilt β p j h) j S b) (fun σ =>
      Flag.weight β (bonds Λ) (axis a (σ ∘ (fun i : ↥Λ => p i.val))) A *
        (σ u).val a * (σ v).val a) := by
  have hp : Continuous fun σ : I → Spin N => σ ∘ (fun i : ↥Λ => p i.val) :=
    continuous_pi fun i => continuous_apply (p i.val)
  have hH := ShortArm.Wall.add_continuous (continuous_tilt β p j h) j S b
  refine mean_nonneg hH ((((Flag.continuous_weight β a Λ A).comp hp).mul
    (continuous_bias u a)).mul (continuous_bias v a)) a ?_
  intro σ hs
  obtain ⟨c,hc,he⟩ := split haj β p h b S σ
  have hs' (i : I) : Positive (fun s => (transform a s σ i).val a) := by
    simp only [flip_hidden]
    exact (Positive.single i).mul (Positive.const (hs i))
  convert (((periodic hβ hi hs A).mul (Positive.const hc.le)).mul
    ((hs' u).mul (hs' v))) using 1
  funext s
  rw [he]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact
