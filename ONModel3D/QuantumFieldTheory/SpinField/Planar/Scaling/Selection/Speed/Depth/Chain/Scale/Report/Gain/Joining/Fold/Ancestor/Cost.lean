module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Control
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the moment root when expressing the scalar recurrences. Pullback to an experiment with the same marginal preserves it exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {k r : ℕ} {A B : ℝ} {f g : Ω → Direction}

def jetCost (p : Law Ω) (k r : ℕ) (f : Ω → Direction) :=
  (p.mean fun x => |testNorm k 1 (f x)| ^ r) ^ ((r:ℝ)⁻¹)

theorem cost_nonneg (p : Law Ω) (k r : ℕ) (f : Ω → Direction) :
    0 ≤ jetCost p k r f :=
  Real.rpow_nonneg (p.mean_nonneg fun _ => pow_nonneg (abs_nonneg _) _) _

theorem cost_bound (p : Law Ω) (k : ℕ) (hr : 0 < r) (f : Ω → Direction) :
    BoundedJet p k r (jetCost p k r f) f := by
  refine ⟨cost_nonneg ..,?_⟩
  rw [jetCost,Real.rpow_inv_natCast_pow (p.mean_nonneg fun _ => pow_nonneg (abs_nonneg _) _) hr.ne']

theorem BoundedJet.cost (h : BoundedJet p k r A f) (hr : 0 < r) :
    jetCost p k r f ≤ A := by
  unfold BoundedJet at h
  refine (Real.rpow_le_rpow
    (p.mean_nonneg fun _ => pow_nonneg (abs_nonneg _) _) h.bound (by positivity : 0 ≤ (r:ℝ)⁻¹)).trans_eq ?_
  exact Real.pow_rpow_inv_natCast h.nonneg hr.ne'

theorem bounded_iff (hr : 0 < r) :
    BoundedJet p k r A f ↔ jetCost p k r f ≤ A :=
  ⟨fun h => h.cost hr,fun he => (cost_bound p k hr f).mono he⟩

theorem zero_cost (p : Law Ω) (k : ℕ) (hr : 0 < r) :
    jetCost p k r (fun _ => 0) = 0 := by
  refine le_antisymm (BoundedJet.cost ?_ hr) (cost_nonneg ..)
  exact Moment.uniform _ _ le_rfl (fun _ => by rw [map_zero,abs_zero])

variable {X : Type} [Fintype X] {q : Law X} {a : Ω → X}

theorem cost_pull (h : ∀ g, p.mean (g ∘ a) = q.mean g) (k r : ℕ) (F : X → Direction) :
    jetCost p k r (F ∘ a) = jetCost q k r F := by
  unfold jetCost
  rw [← h]
  rfl

theorem bounded_pull (h : ∀ g, p.mean (g ∘ a) = q.mean g) (hr : 0 < r)
    (k : ℕ) (F : X → Direction) :
    BoundedJet p k r A (F ∘ a) ↔ BoundedJet q k r A F := by
  rw [bounded_iff hr,bounded_iff hr,cost_pull h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
