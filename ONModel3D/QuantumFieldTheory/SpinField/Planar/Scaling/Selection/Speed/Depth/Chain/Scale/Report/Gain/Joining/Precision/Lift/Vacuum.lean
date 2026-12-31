module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Restore
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring

/-! Extract the scalar partition before summing any letter.
The proof needs only disjoint supports for compatible choices
and accommodates zero entries of the unmodified letter table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Reference
open scoped Classical

variable {I X A : Type*} [CommRing A] [Algebra ℝ A]
    {U : I → Finset X} {c : Finset X} {s t : Finset I} {G : Gas I} {a w : I → ℝ}

def reduced (U : I → Finset X) (p : X → A) (V : I → A) (a : I → ℝ) (i : I) :=
  V i - a i • tile U p i

theorem decompose (h : Supports G s U c) (ht : t ∈ G.families s)
    (p : X → A) (V : I → A) (a : I → ℝ) :
    term U c p V t =
      ∑ b ∈ t.powerset, (∏ i ∈ t \ b, a i) • term U c p (reduced U p V a) b := by
  have he : V = (fun i => reduced U p V a i + a i • tile U p i) := by
    funext i
    rw [reduced,sub_add_cancel]
  unfold term
  nth_rw 1 [he]
  rw [prod_add (reduced U p V a) (fun i => a i • tile U p i),sum_mul]
  refine sum_congr rfl fun b hb => ?_
  have hr := restore (h.separate ht)
    (fun i hi => h.inside i ((G.mem_families.mp ht).1 hi)) (mem_powerset.mp hb) p
  simp only [Algebra.smul_def,prod_mul_distrib,map_prod]
  rw [← hr]
  ring

theorem extract (h : Supports G s U c) (ha : G.Small a w s)
    (p : X → A) (V : I → A) :
    (∑ t ∈ G.families s, term U c p V t) = Real.exp (G.pressure a s) •
      ∑ b ∈ G.families s, ∑ q ∈ (G.marked s b).powerset,
        (∏ f ∈ q, G.adjustment a f) • term U c p (reduced U p V a) b :=
  ha.extract _ _ (fun _ ht => decompose h ht p V a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
