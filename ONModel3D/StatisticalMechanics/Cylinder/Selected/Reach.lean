module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Injective
public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Mirror
import Mathlib.Tactic

/-! Path lengths in the three coordinate directions. -/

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
open Typical (cost cost_add cost_nsmul corner cube)
open FixedCenter.Large.Spectrum (step)

variable {μ : ProbabilityMeasure (PeriodicConfig N (Torus a b d))}
  {B : Finset (Torus a b d)} {w : ℝ}

theorem forward (hμ : StationaryPeriod μ) (hb : 0 ≤ w)
    (h : ∀ i, cost μ B (step (High.box a b d) i) ≤ w)
    {x y z k : ℕ} (hx : x ≤ k) (hy : y ≤ k) (hz : z ≤ k) :
    cost μ B (x,y,z) ≤ 3 * k * w := by
  let v := step (High.box a b d)
  have he : ((x,y,z) : Torus a b d) = x • v 0 + y • v 1 + z • v 2 := by
    unfold v
    rw [step_zero, step_one, step_two]
    ext <;> simp [nsmul_eq_mul]
  have h1 {q : ℕ} (ha : q ≤ k) (i : Fin 3) : cost μ B (q • v i) ≤ k * w :=
    (cost_nsmul hμ B q _).trans ((mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg q)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hb))
  rw [he]
  refine (cost_add hμ _ _ _).trans ((add_le_add ((cost_add hμ _ _ _).trans
    (add_le_add (h1 hx 0) (h1 hy 1))) (h1 hz 2)).trans_eq ?_)
  ring

theorem forward_all (hμ : StationaryPeriod μ) (hb : 0 ≤ w)
    (h : ∀ i, cost μ B (step (High.box a b d) i) ≤ w)
    {P : ℕ} (hn : Size P L a b d) (q : Torus a b d) : cost μ B q ≤ 3 * (P * L.val : ℕ) * w := by
  have hc := forward hμ hb h ((ZMod.val_lt q.1).le.trans hn.ua)
    ((ZMod.val_lt q.2.1).le.trans hn.ub)
    ((ZMod.val_lt q.2.2).le.trans hn.ud)
  simpa using hc

theorem forward_corner (hμ : StationaryPeriod μ) (hb : 0 ≤ w)
    (h : ∀ i, cost μ B (step (High.box a b d) i) ≤ w)
    (k : ℕ) (q : Site) (ha : q ∈ cube 2) :
    cost μ B (High.box a b d (k • q)) ≤ 3 * k * w := by
  have hn (j : Fin 3) : (k • q) j = (((k • q) j).toNat : ℤ) ∧ ((k • q) j).toNat ≤ k := by
    rw [Pi.smul_apply, nsmul_eq_mul]
    rcases corner ha j with hj | hj <;> simp [hj]
  let z (j : Fin 3) := ((k • q) j).toNat
  have he : High.box a b d (k • q) = ((z 0,z 1,z 2) : Torus a b d) := by
    change (((k • q) 0 : ZMod a.val), ((k • q) 1 : ZMod b.val), ((k • q) 2 : ZMod d.val)) = _
    rw [(hn 0).1, (hn 1).1, (hn 2).1, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  rw [he]
  exact forward hμ hb h (hn 0).2 (hn 1).2 (hn 2).2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
end
