module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Local
import Mathlib.Tactic

/-! An estimate in the transfer direction can be applied in any of
the three directions by cycling the coordinates of the torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter High
open Stiffness.Slab (torusKernel)
open LeeYang (mean prior)
open scoped Topology

variable {N L a b d B : ℕ+} {β ρ m h h₀ δ : ℝ} {j : Fin N}

def turn (x : Site) : Site := ![x 2, x 0, x 1]

private theorem mean_rotate (β h : ℝ) (F : (Torus a b d → Spin N) → ℝ) :
    mean (energy N a b d β h) F =
      mean (energy N d a b β h) (fun σ => F (σ ∘ High.rotate a b d)) := by
  have hz : LeeYang.partition (energy N a b d β h) =
      LeeYang.partition (energy N d a b β h) := rotate_Z _ _ _ _ _ _
  rw [LeeYang.mean, LeeYang.mean, hz]
  apply congrArg (· / _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  have ht := FixedCenter.Large.Cylinder.integral_reindex (High.rotate a b d)
    (fun σ => ((F σ * Real.exp (energy N a b d β h σ) : ℝ) : ℂ))
  simpa only [energy_rotate] using ht.symm

theorem mag_rotate (N a b d : ℕ+) (β h : ℝ) : mag N a b d β h = mag N d a b β h := by
  rw [mag_mean, mag_mean, mean_rotate]
  rfl

theorem pair_rotate (j : Fin N) (a b d : ℕ+) (β h : ℝ) (x : Site) :
    pair j a b d β h x = pair j d a b β h (turn x) := by
  rw [pair_mean, pair_mean, mean_rotate]
  rfl

def Near (L : ℕ+) (x : Site) := ∀ i, 2 * (x i).natAbs < L.val

theorem Near.turn {x : Site} (hx : Near L x) : Near L (Mass.turn x) := by
  intro i
  fin_cases i
  · exact hx 2
  · exact hx 0
  · exact hx 1

structure Compared (N L a b d a' b' d' : ℕ+) (β h ε : ℝ) : Prop where
  one : |mag N a b d β h - mag N a' b' d' β h| ≤ ε
  two : ∀ j : Fin N, ∀ x : Site, Near L x →
    |pair j a b d β h x - pair j a' b' d' β h x| ≤ ε

variable {a' b' d' a'' b'' d'' : ℕ+} {ε η : ℝ}

theorem Compared.trans (hc : Compared N L a b d a' b' d' β h ε)
    (hd : Compared N L a' b' d' a'' b'' d'' β h η) :
    Compared N L a b d a'' b'' d'' β h (ε+η) where
  one := (abs_sub_le _ _ _).trans (add_le_add hc.one hd.one)
  two j x hx := (abs_sub_le _ _ _).trans (add_le_add (hc.two j x hx) (hd.two j x hx))

theorem Compared.unrotate (hc : Compared N L d a b d' a' b' β h ε) :
    Compared N L a b d a' b' d' β h ε where
  one := by rw [mag_rotate N a b d, mag_rotate N a' b' d']; exact hc.one
  two j x hx := by
    rw [pair_rotate j a b d, pair_rotate j a' b' d']
    exact hc.two j _ hx.turn

theorem compare (he : Even a.val) (ha : L.val ≤ a.val) (hε : 0 ≤ ε)
    (hs : 4 * I N a b d β h ≤ 1) (hi : 8 * I N a b d β h ≤ ε^2) :
    Compared N L a b d (2*a) b d β h ε where
  one := by
    rw [← sq_le_sq₀ (abs_nonneg _) hε, sq_abs]
    exact (mag_double he hs).trans hi
  two j x hx := by
    rw [← sq_le_sq₀ (abs_nonneg _) hε, sq_abs]
    exact (pair_double he hs j x (by have := hx 0; omega)).trans hi

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
