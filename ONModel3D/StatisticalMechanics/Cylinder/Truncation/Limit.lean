module

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Turn
public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Result
public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Local.Definition

/-! Finite-mode affinities converge to the normalized Fock product and are dominated by the zero mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation

open MeasureTheory Filter Hellinger
open Mehler (Label)
open Restriction (H)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} {ρ β : ℝ}
  {g : H N} {x : Rotor.Field N} {τ : Momentum → ℂ}

theorem paired_factor (S : Finset Label) (hρ : 0 < ρ) (hr : 0 < r) (g : H N)
    (x : Rotor.Field N) (hn : ∀ k, ‖τ k‖ = 1) :
    paired S ρ r g x τ = Real.exp (-ρ * (∑ i, x i ^ 2) / (2 * r)) *
      ∫ z, Ratio.field r z * Ratio.field r (Ratio.turn g τ z) ∂Ratio.reference N S := by
  rw [paired_forward S ρ r g x hn]
  have he := overlap (μ := volume) (ν := Ratio.reference N S)
    (ZeroMode.amplitude ρ r) (ZeroMode.amplitude ρ r ∘ ZeroMode.affine g x)
    (Ratio.field r) (Ratio.field r ∘ Ratio.turn g τ)
  simp only [Function.comp_apply, ZeroMode.twisted_affine hρ hr] at he
  exact he

theorem paired_le (S : Finset Label) (hρ : 0 < ρ) (hr : 0 < r) (g : H N)
    (x : Rotor.Field N) (hn : ∀ k, ‖τ k‖ = 1) :
    paired S ρ r g x τ ≤ Real.exp (-ρ * (∑ i, x i ^ 2) / (2 * r)) := by
  rw [paired_factor S hρ hr g x hn]
  have := Ratio.borel N S
  refine mul_le_of_le_one_right (Real.exp_pos _).le
    (affinity_le (a := Ratio.field r) (b := Ratio.field r ∘ Ratio.turn g τ)
      (Ratio.integral_square N S hr) ?_)
  exact (change _ (Ratio.turn_preserving S g hn) (f := fun p => Ratio.field r p ^ 2)
    ((Ratio.continuous_field N S r).pow 2)).trans (Ratio.integral_square N S hr)

theorem paired_limit (hρ : 0 < ρ) (hr : 0 < r) (g : H N) (x : Rotor.Field N)
    (h₀ : τ 0 = 1) (ha : ∀ u v, τ (u+v) = τ u * τ v) (hn : ∀ k, ‖τ k‖ = 1) :
    Tendsto (fun S : Finset Label => (paired S ρ r g x τ : ℂ))
      atTop (𝓝 (Local.factor ρ r x * Fock.partition r τ g)) := by
  simp only [paired_factor _ hρ hr g x hn, Complex.ofReal_mul, Local.factor, sub_eq_add_neg,
    Real.exp_add, mul_assoc]
  exact (Ratio.affinity_limit hr h₀ ha hn g).const_mul _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
