module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Adic
public import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! A finite projection with a complete family of parameter sheets.
The trace is the sum over all sheets. It descends to the base before
any convergence statement is made. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection

open MvPowerSeries Selection.Valuation
open UniqueCFT.Rigidity.Approx (Conv convergent)

abbrev Formal (ι : Type) := MvPowerSeries ι ℂ

structure Cover (ι β γ κ σ : Type) [Fintype κ] [Fintype σ] where
  sheet : κ → Formal ι →ₐ[ℂ] Formal γ
  source : Formal β →ₐ[ℂ] Formal ι
  target : Formal β →ₐ[ℂ] Formal γ
  commutes : ∀ k p, sheet k (source p) = target p
  basis : σ → Formal ι
  spans : ∀ x, ∃ q : σ → Formal β,
    ∀ k, sheet k x = ∑ j, target (q j) * sheet k (basis j)
  trace : ∀ x, ∃ t, target t = ∑ k, sheet k x

variable {ι β γ κ σ : Type} [Fintype κ] [Fintype σ] (D : Cover ι β γ κ σ)

def Cover.ideal : Ideal (Formal ι) := ⨅ k, RingHom.ker (D.sheet k)

def Cover.coefficient (x : Formal ι) : Formal β := (D.trace x).choose

theorem Cover.total (x : Formal ι) : D.target (D.coefficient x) = ∑ k, D.sheet k x :=
  (D.trace x).choose_spec

theorem Cover.separate [Fintype γ] {x : Formal ι}
    (h : ∀ j, (∑ k, D.sheet k (x * D.basis j)) = 0) (i : κ) : D.sheet i x = 0 := by
  have : IsDomain (Formal γ) := NoZeroDivisors.to_isDomain _
  have : CharZero (Formal γ) := charZero_of_injective_ringHom
    (MvPowerSeries.C (σ := γ) (R := ℂ)).injective
  apply trace_separates (fun k => (D.sheet k).toRingHom) (x := x) _ i
  intro y
  obtain ⟨q,hq⟩ := D.spans y
  change (∑ k, D.sheet k (x*y)) = 0
  simp only [map_mul,hq,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show (∑ k, D.sheet k x * (D.target (q j) * D.sheet k (D.basis j))) =
      D.target (q j) * ∑ k, D.sheet k (x * D.basis j) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul,mul_left_comm]]
  rw [h,mul_zero]

/-- The analytic data for the finite projection. No injectivity of a
sheet on the entire source ring is assumed. -/
structure Regular : Prop where
  injective : Function.Injective D.target
  reflects : ∀ x, Conv (D.target x) → Conv x
  source : ∀ x : convergent β, Conv (D.source (inclusion β x))
  basis : ∀ j, Conv (D.basis j)
  image : ∀ k j, Conv (D.sheet k (D.basis j))
  coordinate : ∀ k j, Conv (D.sheet k (X j))

theorem Regular.coefficient {D : Cover ι β γ κ σ} (h : Regular D) {x : Formal ι}
    (hx : ∀ k, Conv (D.sheet k x)) : Conv (D.coefficient x) := by
  apply h.reflects
  rw [D.total]
  exact Conv.sum _ fun i _ => hx i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection
end
