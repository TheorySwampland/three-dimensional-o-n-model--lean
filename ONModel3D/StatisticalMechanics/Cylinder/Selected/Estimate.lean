module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Reach
public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Gradient
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Budget
import Mathlib.Tactic

/-! The local and global moments on rectangular tori. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory
open High (Torus)
open PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped Topology InnerProductSpace

variable {N L a b d : ℕ+} {β ρ m δ h ε : ℝ}

open Finset
open Typical
open PhaseDiagram.Periodic (blockMoment)
open FixedCenter.Large.Spectrum (step)

variable {P k : ℕ}

theorem gap_budget (N : ℕ+) (hβ : 0 < β) (hw : Size P L a b d)
    (s : ℝ) (hk : 0 < k) (hl : k ≤ L.val) :
    gap (law N β (High.box a b d) s)
      ((cube k).image (High.box a b d)) ≤
      3 * coefficient N β * budget P L.val k (fluctuation (Torus a b d) s) := by
  let p := High.box a b d
  let μ := law N β p s
  let f := fluctuation (Torus a b d) s
  have hf : 0 ≤ f := fluctuation_nonneg _ _
  have hμ : PhaseDiagram.StationaryPeriod μ := stationary N β p s
  have hC := coefficient_pos N hβ
  induction eq : L.val - k using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    let B := (cube k).image p
    let u := √(((k : ℝ)^3)⁻¹) + f
    have hu : 0 ≤ u := add_nonneg (Real.sqrt_nonneg _) hf
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hB : B.Nonempty := (cube_nonempty hk).image _
    have hstep (j : Fin 3) : cost μ B (step p j) ≤ coefficient N β * u := by
      have hc := cost_step N hβ hw.ea hw.eb hw.ed s j hB
      have hcard : B.card = k^3 := (card_image_of_injOn (Selected.cube_inj hw hl)).trans (cube_card _)
      rw [hcard, Nat.cast_pow] at hc
      exact hc
    by_cases h2 : 2 * k ≤ L.val
    · have hj := ih (L.val - 2*k) (by omega) (k := 2*k) (by omega) h2 rfl
      have hd : gap μ B ≤ 3 * k * (coefficient N β * u) +
          gap μ ((cube (2*k)).image p) :=
        gap_add (cube_nonempty (by decide : 0 < 2)) (fun i => p (k • i))
          (block_double (Selected.cube_inj hw hl) (Selected.cube_inj hw h2))
          (forward_corner hμ (mul_nonneg hC.le hu) hstep k)
      refine (hd.trans (add_le_add le_rfl hj)).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have hq := next_budget (l := L.val) (f := f) (Nat.cast_nonneg P) hk'
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq
        (by positivity : 0 ≤ 3 * coefficient N β))
      unfold u f
      ring
    · have hd := gap_le hB (forward_all hμ (mul_nonneg hC.le hu) hstep hw)
      have hq := last_budget (Nat.cast_nonneg P) hk' (by exact_mod_cast hl : (k : ℝ) ≤ L.val)
        (by exact_mod_cast (lt_of_not_ge h2).le) hf
      refine hd.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq
        (by positivity : 0 ≤ 3 * coefficient N β)))
      rw [Nat.cast_mul]
      unfold u f
      ring

theorem estimate (N : ℕ+) (hβ : 0 < β) (hw : Size P L a b d)
    (s : ℝ) (hk : 0 < k) (hl : k ≤ L.val) :
    blockMoment (cube k) (state N β (High.box a b d) s) ≤
      moment N β (High.box a b d) s +
        6 * coefficient N β * ((4 + 2*(P:ℝ)) / √k +
          (P+1)*(L.val * fluctuation (Torus a b d) s)) := by
  have hC := coefficient_pos N hβ
  have h := gap_budget N hβ hw s hk hl
  have he := h.trans (mul_le_mul_of_nonneg_left
    (budget_le (Nat.cast_nonneg k) (fluctuation_nonneg _ _)) (by positivity))
  refine (block_le N β _ s (Selected.cube_inj hw hl)).trans
    (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left he zero_le_two).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
end
