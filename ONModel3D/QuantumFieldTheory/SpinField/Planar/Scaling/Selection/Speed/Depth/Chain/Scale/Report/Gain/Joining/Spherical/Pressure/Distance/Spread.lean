module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Fee
import Mathlib.Tactic.Ring

/-! With one unit of exponent left in the decoder estimate, each
component carries an additional factor equal to the inverse
exponential of its total registered size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Translation.Vacuum Fusion Finset
open Real (exp)
open scoped Classical

variable {I J X A F : Type} [CommSemiring A]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Gas I} {H : Gas X} {S : Finset I} {T : Finset (Finset X)}
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {d : I → ℕ} {l : J → ℕ} {U : I → Finset X} {N : X → Finset X}
    {B α : ℝ} {K : ∀ j, P j → A} {Y : Finset X → A →+ F}
    {r : Registration (blocks G) (pieces G S) H T J}

def volume (l : J → ℕ) (t : Finset J) := ∑ j ∈ t, l j

omit [∀ j, NormedSpace ℂ (P j)] in
theorem discount (p : ∀ j, P j) (t : Finset J) :
    componentCost (Registration.scaled p (α-1) l) l t =
      exp (-(volume l t:ℝ)) * componentCost (Registration.scaled p α l) l t := by
  have he : ∏ j ∈ t, Registration.scaled p (α-1) l j =
      exp (-(volume l t:ℝ)) * ∏ j ∈ t, Registration.scaled p α l j := by
    rw [volume,Nat.cast_sum,← sum_neg_distrib,Real.exp_sum,← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [Registration.scaled,Registration.scaled,
      show (α-1)*(l j:ℝ) = -(l j:ℝ)+α*(l j:ℝ) by ring,Real.exp_add]
    ring
  rw [componentCost,componentCost,he,mul_assoc]

theorem spare (h : r.Priced K Y (α-1) l) (p : ∀ j, P j)
    {t : Finset J} (ht : t ∈ sets H r.domain r.site)
    (ha : (lift (blocks G) r.label).Allowed t) :
    ‖Y (t.biUnion r.site) (∏ j ∈ t, K j (p j))‖ ≤
      exp (-(volume l t:ℝ)) * componentCost (Registration.scaled p α l) l t :=
  (r.estimate h p t ht ha).trans_eq (discount p t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
