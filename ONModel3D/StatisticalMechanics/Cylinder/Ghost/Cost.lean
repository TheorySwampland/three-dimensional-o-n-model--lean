module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Interaction
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Regular
import Mathlib.Tactic

/-! The normalized conditional Dirichlet cost for a visible derivative.
Multiplying by the mass recovers the exact quadratic and Hessian terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory MvPolynomial
open Projection (Poly ev visible outside mem_outside continuous_ev)
open FixedCenter.Large.Sign (Blind blind_ev grad grad_visible)
open QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign (interaction interaction_symm
  interaction_nonneg mass first entry m M mass_pos entry_nonneg m_nonneg M_nonneg M_comm entry_comm
  field conduct continuous_field continuous_conduct blind_field blind_conduct)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β h : ℝ} {p : Site →+ T} {ψ : Poly T N}

theorem weighted_cost (β : ℝ) (p : Site →+ T) (h : ℝ) (x u : T → ℝ) :
    let A := interaction β p
    let c : T → ℝ := fun _ => h
    Radial.energy β h p (m A c x) (M A c x) u * mass A c x =
      ∑ i, (h * (u i * u i * first A c i x) +
        ∑ j, (A j i * (u i * u i * entry A c i j x) -
          u i * (u j * A j i) * entry A c i j x)) := by
  intro A c
  have hm := mass_pos (A := A) (c := c) x
  rw [Radial.energy, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold m
    field_simp
  · rw [← interaction_cost β p (M_comm (interaction_symm β p) x), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold M
    change A j i * (entry A c i j x / mass A c x * _) * _ = _
    field_simp

omit [AddCommGroup T] [Fintype T] [DecidableEq T] in
theorem continuous_w (ψ : Poly T N) (k : Fin N) : Continuous (w ψ k) :=
  continuous_pi fun _ => continuous_ev _

def cost (β : ℝ) (p : Site →+ T) (h : ℝ) (ψ : Poly T N) (k : Fin N) (σ : T → Spin N) : ℝ :=
  Radial.energy β h p (Cylinder.Sign.field β p h σ) (conduct β p h σ) (w ψ k σ)

theorem continuous_cost (β : ℝ) (p : Site →+ T) (h : ℝ) (ψ : Poly T N) (k : Fin N) :
    Continuous (cost β p h ψ k) := by
  have hw (i : T) : Continuous (fun σ => w ψ k σ i) := continuous_ev _
  unfold cost Radial.energy
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_field i).mul ((hw i).pow 2))).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun d _ =>
        (continuous_conduct i _).mul (((hw i).sub (hw _)).pow 2)))

theorem cost_nonneg (hβ : 0 ≤ β) (hh : 0 ≤ h) (p : Site →+ T) (ψ : Poly T N)
    (k : Fin N) (σ : T → Spin N) : 0 ≤ cost β p h ψ k σ := by
  have hm (i : T) : 0 ≤ Cylinder.Sign.field β p h σ i :=
    m_nonneg (interaction_symm β p) (interaction_nonneg hβ p) (fun _ => hh) _ i
  have hM (i j : T) : 0 ≤ conduct β p h σ i j :=
    M_nonneg (interaction_symm β p) (interaction_nonneg hβ p) (fun _ => hh) _ i j
  exact add_nonneg (mul_nonneg hh (Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)))
    (mul_nonneg hβ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun d _ =>
      mul_nonneg (hM i _) (sq_nonneg _)))

theorem blind_cost (β : ℝ) (p : Site →+ T) (h : ℝ) (hψ : ψ ∈ visible T 0 0) (k : Fin N) :
    Blind 0 (cost β p h ψ k) := by
  intro ε σ
  have hm (i : T) : Cylinder.Sign.field β p h (FixedCenter.Large.Sign.flip 0 ε σ) i = Cylinder.Sign.field β p h σ i :=
    blind_field i ε σ
  have hM (i j : T) : conduct β p h (FixedCenter.Large.Sign.flip 0 ε σ) i j = conduct β p h σ i j :=
    blind_conduct i j ε σ
  have hw (i : T) : w ψ k (FixedCenter.Large.Sign.flip 0 ε σ) i = w ψ k σ i :=
    blind_ev (grad_visible hψ i k) ε σ
  simp only [cost, Radial.energy, hm, hM, hw]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
