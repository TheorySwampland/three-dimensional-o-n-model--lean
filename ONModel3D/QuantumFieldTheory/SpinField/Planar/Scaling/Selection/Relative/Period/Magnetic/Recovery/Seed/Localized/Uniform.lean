module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Bounded
import Mathlib.Tactic.Linarith

/-! The cost of the enlarged layout does not depend on the positions. Thus one bound works for all nearby ordinary probes of a given arity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

open Full (Chart testAt)
open Module
open Placement (empty)
open Slot (point)

variable {γ : ℝ} {P : Probes n F q} {R : Family → Jet ℂ n}
    (g : Chart η P R) (hr : Initial.Place.Invariant F R)
    (h : Plan F q x j l) (r : Room F q η γ)
    (p : Slot.Placement F q) (c : Fin k → Fin 2)

theorem pure_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : Jet ℂ n) (v : X) (hv : ‖v‖ ≤ 1) :
    ‖Power.pure u v‖ ≤ ∑ i, ‖component i u‖ := by
  refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i => ?_
  rw [Power.pure,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans
    (single_le_sum (f := fun j => ‖component j u‖) (fun _ _ => norm_nonneg _) (mem_univ i))

include g hr h r p in
theorem uniform (L : Dual ℝ (Jet ℂ n)) :
    ∃ C ≥ (0:ℝ), ∀ z : Fin k → Point 2, Plan F q z j l →
      ∀ v : Mass F q, ‖v‖ ≤ 1 → ‖L (testAt (P (exteriorWord z c (orbitUnit F j))) v)‖ ≤ C := by
  let d := (h.layout 0 ∅).cost η.val
  let T := Recovery.probe (P empty) L
  let U (i) := Power.pure (1 : Jet ℂ n) (point η (r.centerLeg p (c i)))
  let G := toll n (k+1) * d
  let C := ∑ i : Index n, ‖component i 1‖
  have hG : 0 ≤ G := mul_nonneg (toll_nonneg _ _) ((h.layout 0 ∅).cost_pos η.val).le
  have hc : 0 ≤ C := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨‖T‖ * (G * (C * ∏ i, ‖U i‖)),mul_nonneg (norm_nonneg _) (mul_nonneg hG
    (mul_nonneg hc (prod_nonneg fun _ _ => norm_nonneg _))),fun z hz v hv => ?_⟩
  let f := (hz.layout 0 ∅).product η r.fit.one r.upper
  let V := Power.pure (1 : Jet ℂ n) v
  have he : T (lift n f (Fin.cons V U)) =
      L (testAt (P (exteriorWord z c (orbitUnit F j))) v) := by
    rw [lift_apply]
    unfold T
    rw [Recovery.probe_apply]
    have hh := hz.pure g hr r p c V (1 : Jet ℂ n)
    refine (congrArg L hh).trans ?_
    rw [one_pow,one_mul]
    unfold V
    rw [pair_pure,mul_one]
    rfl
  rw [← he]
  refine T.le_opNorm_of_le (((lift n f).le_opNorm _).trans ?_)
  have hf : ‖lift n f‖ ≤ G := (lift_bound _ _).trans (mul_le_mul_of_nonneg_left
    ((hz.layout 0 ∅).norm_product_le η r.fit.one r.upper) (toll_nonneg n (k+1)))
  refine mul_le_mul hf ?_ (prod_nonneg fun _ _ => norm_nonneg _) hG
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  exact mul_le_mul_of_nonneg_right (pure_le _ v hv) (prod_nonneg fun _ _ => norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
