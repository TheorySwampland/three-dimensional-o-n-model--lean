module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Measurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both ends advance by one angular slot, even on the long arcs.
The positive base may be longer than a quarter turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set Real
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop

/-- The sum of the charges from extending one end repeatedly. -/
def prefixCost (K : ℕ → ℝ) (m : ℕ) : ℝ := ∑ k ∈ Finset.Ioc 0 m, K k

/-- An integer reading with pole J and one-step charges K. -/
def reading (J : ℝ) (K : ℕ → ℝ) (n : ℕ) : ℝ :=
  J - 2 * ∑ l ∈ Finset.Ioc (4*n) (12*n), prefixCost K (l-2)

/-- Equal additions to a base of k slots. -/
def twin (S : Finset Sweep.Site → ℝ) (d r : ℝ) (n k : ℕ) : ℝ :=
  Lattice.charge S d r (Loop.arc n) (k * Loop.arc n) (Loop.arc n)

variable {n k l : ℕ} {S : Finset Sweep.Site → ℝ} {d R r M : ℝ}

theorem twin_nonneg (hs : Submodular S) (d r : ℝ) (n k : ℕ) :
    0 ≤ twin S d r n k :=
  Lattice.charge_nonneg hs ..

theorem total (hn : 0 < n) (hk : k + 2 ≤ 12*n) :
    Loop.arc n + k * Loop.arc n + Loop.arc n ≤ π + π/2 := by
  have hk' : (k : ℝ) + 2 ≤ 12 * n := by exact_mod_cast hk
  have h := mul_le_mul_of_nonneg_right hk' (Lattice.angle_pos hn).le
  rw [mul_assoc, Lattice.width hn, angleWidth] at h
  linarith only [h]

theorem twin_eq (S : Finset Sweep.Site → ℝ) (h : Gap d r)
    (hn : 0 < n) (hk : k + 2 ≤ 12*n) :
    let f := fun j : ℕ => entropy S d r (j * Loop.arc n)
    twin S d r n k = 2 * f (k+1) - f k - f (k+2) := by
  have ha := (Lattice.angle_pos hn).le
  dsimp only
  rw [twin, Lattice.charge_eq S h ha (mul_nonneg (Nat.cast_nonneg _) ha) ha (total hn hk),
    Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring_nf

theorem endpoint_sum (S : Finset Sweep.Site → ℝ) (h : Gap d r)
    (hn : 0 < n) (hl : l ∈ Finset.Ioc (4*n) (12*n)) :
    Lattice.endpoint S d r n l = prefixCost (twin S d r n) (l-2) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hl
  let f (j : ℕ) := entropy S d r (j * Loop.arc n)
  let g (j : ℕ) := f (j+1) - f (j+2)
  have hm : ∀ k ∈ Finset.Ioc 0 (l-2), twin S d r n k = g k - g (k-1) := by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ioc.mp hk
    have hv : twin S d r n k = 2 * f (k+1) - f k - f (k+2) :=
      twin_eq S h hn (by omega)
    unfold g
    rw [hv, show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega]
    ring
  rw [prefixCost, Finset.sum_congr rfl hm, Lattice.telescope g 0 _ (Nat.zero_le _),
    Lattice.endpoint_eq S h hn hl]
  dsimp only [g, f]
  rw [show l-2+1 = l-1 by omega, show l-2+2 = l by omega]
  norm_num
  ring

theorem value (hb : SiteBound S M) (h : Gap (R+r) r) (hn : 0 < n) :
    Lattice.value S R r n = reading (Ratio.pole S R r) (twin S (R+r) r n) n := by
  rw [Lattice.value_eq hb h hn, reading, Ratio.pole_eq hb h]
  exact congrArg (fun z : ℝ => (actual S h).contact - 2 * z)
    (Finset.sum_congr rfl fun _ hl => endpoint_sum S h hn hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
