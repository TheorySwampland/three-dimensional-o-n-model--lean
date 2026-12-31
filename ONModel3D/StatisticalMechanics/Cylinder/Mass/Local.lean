module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Period
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Ward
import Mathlib.Tactic

/-! Single-site magnetization and the transverse two-point function
are bounded segment tests. A negative displacement can be reversed
before restricting the test to the first half of the period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter High
open Stiffness.Slab (torusKernel)
open LeeYang (mean prior)
open scoped Topology

variable {N L a b d B : ℕ+} {β ρ m h h₀ δ : ℝ} {j : Fin N}

open FixedCenter.Large

def mag (N a b d : ℕ+) (β h : ℝ) :=
  Response.level β (High.box a b d) (0 : Fin N) h

def pair (j : Fin N) (a b d : ℕ+) (β h : ℝ) (x : Site) :=
  torusKernel 0 j β h (High.box a b d) (High.box a b d x)

theorem energy_tilt (N a b d : ℕ+) (β h : ℝ) :
    energy N a b d β h = Response.tilt β (High.box a b d) (0 : Fin N) h :=
  funext fun σ => spins_eq β h _ σ

theorem mag_mean (N a b d : ℕ+) (β h : ℝ) :
    mag N a b d β h = mean (energy N a b d β h) (fun σ => (σ 0).val 0) := by
  rw [energy_tilt, Response.mean_level]
  rfl

theorem pair_mean (j : Fin N) (a b d : ℕ+) (β h : ℝ) (x : Site) :
    pair j a b d β h x = mean (energy N a b d β h)
      (fun σ => (σ 0).val j * (σ (High.box a b d x)).val j) := by
  rw [energy_tilt, pair, Susceptibility.Kernel.torus_eq_pair]
  rfl

theorem pair_neg (j : Fin N) (a b d : ℕ+) (β h : ℝ) (x : Site) :
    pair j a b d β h (-x) = pair j a b d β h x := by
  simp only [pair, map_neg, Susceptibility.Kernel.torus_eq_pair, Response.pair_neg]

theorem mag_double (he : Even a.val) (hs : 4 * I N a b d β h ≤ 1) :
    (mag N a b d β h - mag N (2*a) b d β h)^2 ≤ 8 * I N a b d β h := by
  let F (s : Fin (a.val/2+1) → Slice N b d) := (s 0 0).val 0
  have hc : Continuous F := (Response.continuous_spin_coord 0 0).comp (continuous_apply 0)
  have ht := half_bound he hs hc (fun s => Response.abs_coord_le _ _)
  rw [mag_mean, mag_mean]
  simpa only [F, window, Fin.val_zero, Nat.cast_zero, Prod.mk_zero_zero] using ht

private theorem pair_forward (he : Even a.val) (hs : 4 * I N a b d β h ≤ 1)
    (j : Fin N) (x : Site) (hx : 0 ≤ x 0) (hu : (x 0).natAbs ≤ a.val/2) :
    (pair j a b d β h x - pair j (2*a) b d β h x)^2 ≤ 8 * I N a b d β h := by
  let t : Fin (a.val/2+1) := ⟨(x 0).natAbs, by omega⟩
  let z : Surface b d := (x 1, x 2)
  let F (s : Fin (a.val/2+1) → Slice N b d) := (s 0 0).val j * (s t z).val j
  have hc : Continuous F := ((Response.continuous_spin_coord 0 j).comp (continuous_apply 0)).mul
    ((Response.continuous_spin_coord z j).comp (continuous_apply t))
  have hb (s) : |F s| ≤ 1 := by
    unfold F
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Response.abs_coord_le _ _)).trans
      (Response.abs_coord_le _ _)
  have hc' (w : ℕ+) : (t.val : ZMod w.val) = (x 0 : ℤ) := by
    rw [← Int.cast_natCast, show (t.val : ℤ) = x 0 by exact Int.natAbs_of_nonneg hx]
  have ht := half_bound he hs hc hb
  rw [pair_mean, pair_mean]
  simpa only [F, window, Fin.val_zero, Nat.cast_zero, Prod.mk_zero_zero, hc', z, High.box,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk] using ht

theorem pair_double (he : Even a.val) (hs : 4 * I N a b d β h ≤ 1)
    (j : Fin N) (x : Site) (hu : (x 0).natAbs ≤ a.val/2) :
    (pair j a b d β h x - pair j (2*a) b d β h x)^2 ≤ 8 * I N a b d β h := by
  by_cases hx : 0 ≤ x 0
  · exact pair_forward he hs j x hx hu
  rw [← pair_neg j a b d β h x, ← pair_neg j (2*a) b d β h x]
  exact pair_forward he hs j (-x) (by simp [le_of_not_ge hx]) (by simpa using hu)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
