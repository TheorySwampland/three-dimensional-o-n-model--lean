module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Pair
import Mathlib.Tactic

/-! Repeat the original half-period kernel to realize every integral multiple of the period. -/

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

open LayerBridge.Capacity (splice)

def profile (N b d : ℕ+) (β h : ℝ) (t : ZMod L.val) : C(Slice N b d, ℝ) :=
  ⟨fun s => root (J β (box L b d)) (field N L b d h) (plane b d t)
    (fun z => s z.2), (continuous_root _ _ _).comp (continuous_pi fun z => continuous_apply z.2)⟩

theorem profile_at (t : ZMod L.val) (σ : Torus L b d → Spin N) :
    profile N b d β h t (atLayer t σ) =
      root (J β (box L b d)) (field N L b d h) (plane b d t) σ := by
  simp only [profile, ContinuousMap.coe_mk, root]
  refine congrArg (fun v => Real.exp ((1/2:ℝ) * v))
    (outer_congr (J_symm β _) fun z hz => ?_)
  change σ (t,z.2) = σ z
  exact congrArg σ (Prod.ext (plane_mem.mp hz).symm rfl)

theorem read_splice (η σ : Torus L b d → Spin N) :
    read (splice (plane b d 0 ∪ plane b d (antipode L)) η σ) = read σ := by
  apply Prod.ext <;> funext z <;> simp [read, atLayer, splice, plane_mem]

theorem half_square (N b d : ℕ+) (β h : ℝ) (hL : Even L.val) :
    square (law N b d) (half N L b d β h) = Z N L b d β h :=
  (pair_test N b d β h hL).square_eq

variable {M : ℕ+}

theorem half_repeat (N b d : ℕ+) (β h : ℝ) (hL : Even L.val) (hr : 0 < r)
    (hM : M.val = r*L.val) :
    power (law N b d) (half N L b d β h) (r-1) = half N M b d β h := by
  have hel := hL.two_dvd
  have hl := L.pos
  have he : M.val = (r * (L.val/2)) * 2 := by rw [hM, mul_assoc, Nat.div_mul_cancel hel]
  rw [half, half, power_power, Nat.sub_add_cancel hr, Nat.sub_add_cancel (by omega : 1 ≤ L.val/2)]
  exact congrArg _ (by rw [he, Nat.mul_div_cancel _ (by decide : 0 < 2)])

theorem repeat_bound (N b d : ℕ+) (β h : ℝ) (hL : Even L.val) (hr : 0 < r)
    (hM : M.val = r*L.val) :
    |Real.log (Z N M b d β h) - r * Real.log (Z N L b d β h)| ≤
      (r:ℝ) * I N L b d β h := by
  have hm : Even M.val := hM ▸ hL.mul_left _
  have ht := (pair_test N b d β h hL).bound (pair_base N b d hL)
    (J_symm _ _) (half_pos N L b d β h) (half_symm _ _ _ _ _ _) (continuous_read N L b d)
    (A := plane b d 0) (B := plane b d (antipode L)) read_splice
    (profile N b d β h (0 : ZMod L.val)) (profile N b d β h (antipode L))
    (profile_at _) (profile_at _) hr
  rw [half_repeat N b d β h hL hr hM, half_square _ _ _ _ _ hm] at ht
  exact ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
