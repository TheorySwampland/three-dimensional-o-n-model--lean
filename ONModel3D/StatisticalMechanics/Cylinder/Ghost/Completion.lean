module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Flux
public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Cost
public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Hessian
import Mathlib.Tactic

/-! Sum the visible costs and complete the conditional square using
the Schur bound on the table of paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory MvPolynomial
open Projection (Poly ev visible outside mem_outside ev_mul ev_C evC evC_apply)
open FixedCenter.Large.Sign (Blind blind_ev grad grad_visible bend height gain hidden
  hiddenC reading totalL totalL_mono)
open QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign (interaction interaction_symm
  interaction_nonneg mass first entry m M mass_pos entry_nonneg m_nonneg M_nonneg M_comm entry_comm
  continuous_first continuous_mass continuous_entry axis)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β h : ℝ} {p : Site →+ T} {ψ : Poly T N}

def fees (β : ℝ) (p : Site →+ T) (h : ℝ) (ψ : Poly T N) : C(T → Spin N, ℝ) :=
  ⟨fun σ => ∑ k ∈ outside (0:Fin N) 0, cost β p h ψ k σ,
    continuous_finsetSum _ fun _ _ => continuous_cost _ _ _ _ _⟩

theorem blind_fees (β : ℝ) (p : Site →+ T) (h : ℝ) (hψ : ψ ∈ visible T 0 0) :
    Blind 0 (fees β p h ψ) :=
  fun ε σ => Finset.sum_congr (rfl : outside (0:Fin N) 0 = _) fun k _ => blind_cost β p h hψ k ε σ

theorem fluxC_full (β : ℝ) (p : Site →+ T) (h : ℝ) (hψ : ψ ∈ visible T 0 0) (σ : T → Spin N) :
    fluxC 0 (full N β p h) ψ σ = flux β p h ψ σ :=
  flux_action (interaction_symm β p) (visible_potential N β p) hψ σ

omit [AddCommGroup T] [DecidableEq T] in
theorem complete {Z : ℝ} (hZ : 0 < Z) (H : ℝ) (n g : T → ℝ) (E : T → T → ℝ)
    (hG : Z * ∑ i, ∑ j, g i * g j * E i j ≤ (∑ i, g i * n i) ^ 2) :
    H * H * Z - ∑ j, H * g j * n j -
      ∑ j, (g j * H * n j - ∑ i, g j * g i * E i j) ≤
    (H - ∑ j, n j / Z * g j) ^ 2 * Z := by
  let t := ∑ j, g j * n j
  have h₁ : ∑ j, n j / Z * g j = t / Z := by
    unfold t
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h₂ : ∑ j, H * g j * n j = H * t := by
    unfold t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h₃ : ∑ j, g j * H * n j = H * t := by
    unfold t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h₄ : ∑ j, ∑ i, g j * g i * E i j ≤ t ^ 2 / Z := by
    rw [le_div_iff₀ hZ, mul_comm, Finset.sum_comm]
    exact le_trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [mul_comm (g j) (g i)]))) hG
  have h₅ : (H - t / Z) ^ 2 * Z = H * H * Z - 2 * (H * t) + t ^ 2 / Z := by
    field_simp
    ring
  rw [Finset.sum_sub_distrib, h₁, h₂, h₃, h₅]
  linarith only [h₄]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
