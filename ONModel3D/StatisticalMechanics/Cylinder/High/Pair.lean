module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Ring
import Mathlib.Tactic

/-! The two-layer disintegration at nonzero field and at vanishing interactions for the product prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open Stiffness.Markov (spins)
open LeeYang (partition prior)
open FixedCenter.Large.Cylinder (power square Hermitian)

variable {r : ℕ}

def width (j : ℕ) : ℕ+ := ⟨j+j+2, by omega⟩

theorem read_eq (j : ℕ) (σ : Torus (width j) b d → Spin N) :
    read σ = (rows σ (0 : Fin (j+j+2)), rows σ (Periodic.mark j j).succ) := by
  have h₁ : antipode (width j) =
      ZMod.finEquiv (j+j+2) (Periodic.mark j j).succ := by
    apply ZMod.val_injective (n := j+j+2)
    change (((((j+j+2)/2:ℕ) : ZMod (j+j+2))).val) = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), FixedCenter.Large.Fold.val_finEquiv,
      Fin.val_succ, Periodic.mark]
    simp only
    omega
  unfold read
  rw [h₁]
  refine Prod.ext ?_ rfl
  funext x
  change σ (0,x) = σ (ZMod.finEquiv (j+j+2) 0,x)
  rw [map_zero]
  rfl

theorem pair_test (N b d : ℕ+) (β h : ℝ) (hL : Even L.val) :
    Test (J β (box L b d)) (field N L b d h) (law N b d) read (half N L b d β h) := by
  obtain ⟨n,hn⟩ := L
  change Even n at hL
  obtain ⟨j,hj⟩ : ∃ j, n = j+j+2 := by
    obtain ⟨k,hk⟩ := hL
    exact ⟨k-1, by omega⟩
  subst n
  intro F hF
  let L := width j
  let K := step N b d β h
  have he : half N L b d β h = power (law N b d) K j := by
    rw [half, show L.val / 2 - 1 = j by change (j+j+2)/2 - 1 = j; omega]
  change (∫ σ, F (read σ) * Real.exp (energy N (width j) b d β h σ) ∂prior (Torus (width j) b d) N) =
    ∫ x, ∫ y, F (x,y) * half N L b d β h (x,y)^2 ∂law N b d ∂law N b d
  simp only [step_product, read_eq, he]
  exact (integral_rows (L := L) (fun s => F (s 0, s (Periodic.mark j j).succ) *
    ∏ i, K (s i, s (i+1)))).trans (integral_ring (law N b d) K (step_symm _ _ _ _ _) j ⟨F,hF⟩)

theorem half_free (N L b d : ℕ+) (z : Slice N b d × Slice N b d) : half N L b d 0 0 z = 1 := by
  have ht (j : ℕ) (z : Slice N b d × Slice N b d) :
      power (law N b d) (step N b d 0 0) j z = 1 := by
    induction j generalizing z with
    | zero => simp [power, step, inside]
    | succ j ih =>
      rcases z with ⟨s,t⟩
      rw [FixedCenter.Large.Cylinder.power_succ, FixedCenter.Large.Cylinder.comp_apply]
      simp only [ih, mul_one]
      simp [step, inside]
  exact ht _ z

theorem pair_base (N b d : ℕ+) (hL : Even L.val) :
    Base (law N b d) (read (N:=N) (L:=L) (b:=b) (d:=d)) := by
  intro F hF
  have hp := pair_test N b d 0 0 hL F hF
  have he (σ : Torus L b d → Spin N) :
      spins (J 0 (box L b d)) (field N L b d 0) σ = 0 := by
    unfold field
    rw [spins_eq, FixedCenter.Large.action, zero_mul, zero_mul, add_zero]
  simpa only [he, Real.exp_zero, half_free, one_pow, mul_one] using hp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
