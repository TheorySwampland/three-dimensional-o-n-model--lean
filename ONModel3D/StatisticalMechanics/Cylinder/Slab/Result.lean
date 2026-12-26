module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Bridge
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Periodic
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width
import Mathlib.Tactic

/-! Frequency estimate (5). Both unobserved intervals have exactly
L/2−2k transition steps. The only normalization cost is the full
vacuum-normalized heat trace over the periodic cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

open Band

theorem twice_slice (hn : extent (2*k) n = L.val / 2 + 2*k) (i : Fin N) (d a : ℕ)
    (σ : Periodic.T L.val L → Spin N) :
    twice n (batch i k d a) (fun j => Periodic.slice (j.val : ZMod L.val) σ) =
      double i k d a σ := by
  have he (j : Fin (2*k+1)) :
      ((↑(Fin.natAdd (2*k+1) (Fin.natAdd n j.rev)).val : ZMod L.val)) =
        ↑(L.val / 2 + 2*k) - j.val := by
    rw [← Nat.cast_sub (by omega : j.val ≤ L.val / 2 + 2*k)]
    refine congrArg Nat.cast ?_
    simp only [Fin.val_natAdd, Fin.val_rev]
    unfold extent at hn
    omega
  unfold twice first second double
  simp only [Fin.val_castAdd, he]

theorem bound (hβ : 0 ≤ β) (hL : Even L.val) (hk : 0 < k) (hs : 4 * k < L.val)
    (i : Fin N) (d a : ℕ) :
    high L β i k d a ^ 2 ≤ Shape.theta N L β 1 *
      ∫ σ, double i k d a σ ∂Periodic.law N L β L.val := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show L.val / 2 - 2*k ≠ 0 by
    obtain ⟨t,ht⟩ := hL
    omega)
  have hw : extent (2*k) n = L.val / 2 + 2*k := by unfold extent; omega
  have hl : L.val = extent (2*k) n + (n+1) := by obtain ⟨t,ht⟩ := hL; omega
  have hp := Shape.theta_pos N hβ hL Nat.one_pos
  have hh := continuous_batch L i k d a
  have he := Increment.periodic_bridge hβ (by omega : 0 < extent (2*k) n)
    (Nat.succ_pos n) hl (continuous_twice n hh)
  rw [Shape.theta, one_mul] at hp ⊢
  simp_rw [twice_slice hw i d a] at he
  rw [he, mul_div_cancel₀ _ hp.ne']
  exact path_bridge hβ (by omega) n hh

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
