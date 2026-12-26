module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Section
import Mathlib.Tactic

/-! On a closed path the two half-weights of each transverse layer
combine to the full interaction of that layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory PhaseDiagram FixedCenter
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {n : ℕ} {β : ℝ}

theorem weight [NeZero n] (β : ℝ) (σ : T n L → Spin N) :
    torusWeight β (prismMap n L.val) σ =
      ∏ j, kernel β (layers σ j) (layers σ (j+1)) := by
  have hs : (∑ j : ZMod n, horizontal (layers σ (j+1))) =
      ∑ j, horizontal (layers σ j) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun j => horizontal (layers σ j))
  change Real.exp (Large.action β (prismMap n L.val) σ) =
    ∏ j, Real.exp (β * ((horizontal (layers σ j) + horizontal (layers σ (j+1))) / 2 +
      vertical (layers σ j) (layers σ (j+1))))
  rw [← Real.exp_sum,action_layers]
  congr 1
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,hs]
  ring

theorem weight_ring (β : ℝ) (n : ℕ) (σ : T (n+2) L → Spin N) :
    (torusWeight β (prismMap (n+2) L.val) σ : ℂ) =
      Large.Charge.ring (Vacuum.K N L β) (n+1) (layers σ) := by
  rw [weight,Complex.ofReal_prod]
  rfl

theorem integral_ring (β : ℝ) (n : ℕ) (F : (Fin (n+2) → Layer N L) → ℂ) :
    (∫ σ, F (layers σ) * (torusWeight β (prismMap (n+2) L.val) σ : ℂ)
      ∂spinProduct N (T (n+2) L)) =
    ∫ s, F s * Large.Charge.ring (Vacuum.K N L β) (n+1) s
      ∂Measure.pi (fun _ : Fin (n+2) => Vacuum.law N L) := by
  simp only [weight_ring]
  exact integral_layers (n := n+2) (fun s => F s *
    Large.Charge.ring (Vacuum.K N L β) (n+1) s)

theorem partition (N L : ℕ+) (hβ : 0 ≤ β) [NeZero n] (hn : 2 ≤ n) :
    Spectral.partition N L β n = torusPartition N β (prismMap n L.val) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := integral_ring (N := N) (L := L) β j (fun _ => 1)
  simp only [one_mul,integral_complex_ofReal] at h
  rw [Large.Charge.integral_ring (Vacuum.hermitian N L β) (Spectral.positive N L hβ)] at h
  rw [Spectral.partition,Nat.add_sub_cancel]
  exact Complex.ofReal_injective h.symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
