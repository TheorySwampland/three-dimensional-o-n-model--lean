module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Shell.Rapid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Cut
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation
import Mathlib.Tactic.Linarith

/-! Center a stack of shells on any transverse insertion. Translate the
interaction, the two spins and the finite free volume together. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Current.Twist (action transverse weight_action)
open Thermal.Dose (arm)
open Sphere.Barrier.Shell (Stock loss)
open Equator.Window.Bridge (in_cube)
open Equator.Window.Ramp (neighbor_ball)

variable {Λ : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : ↥Λ → ℝ}
    {K k δ : ℝ} {s R n : ℕ}

theorem transverse_move (a : Site) (f : ↥Λ → ℝ) (i j : ↥Λ) :
    transverse Λ f i j =
      transverse (move a Λ) (f ∘ (moveIndex a Λ).symm) (moveIndex a Λ i) (moveIndex a Λ j) := by
  let g := f ∘ (moveIndex a Λ).symm
  have he (η : Pattern 2 Λ) :
      Real.exp (action (move a Λ) g (movePattern 2 a Λ η)) = Real.exp (action Λ f η) := by
    rw [weight_action,weight_action,PhaseDiagram.XY.free_weight_move]
    refine congrArg (_ * ·) (congrArg Real.exp ?_)
    rw [LeeYang.projection,LeeYang.projection]
    exact (Fintype.sum_equiv (moveIndex a Λ) _ _ fun x => by
      simp only [g,Function.comp_apply,Equiv.symm_apply_apply,movePattern_apply]).symm
  have hmove (F : Pattern 2 (move a Λ) → ℝ) :
      (∫ η, F η ∂LeeYang.prior ↥(move a Λ) 2) =
        ∫ η, F (movePattern 2 a Λ η) ∂LeeYang.prior ↥Λ 2 :=
    (integral_movePattern a Λ F).symm
  change LeeYang.mean (action Λ f) (fun σ => (σ i).val 1 * (σ j).val 1) =
    LeeYang.mean (action (move a Λ) g)
      (fun σ => (σ (moveIndex a Λ i)).val 1 * (σ (moveIndex a Λ j)).val 1)
  rw [LeeYang.mean,LeeYang.mean,LeeYang.partition,LeeYang.partition,hmove,hmove]
  simp only [he,movePattern_apply]

theorem rapid_at (i j : ↥Λ) (hR : 8 ≤ R) (hk : 1 < k) (hδ : 0 ≤ δ)
    (h : Stock ν K k δ (move (-i.val) Λ) R n) (hp : 0 ≤ f)
    (hb : ∀ a : ↥Λ, a.val ∈ move i.val (box (1024^n*R)) \ move i.val (box R) → δ ≤ f a)
    (hs : 2*s+1 ≤ R) (hi : move i.val (box R) ⊆ Λ)
    (hj : move j.val (box (s+1)) ⊆ Λ)
    (hd : ((1024^n*R:ℕ):ℝ) + (s+1) < dist i.val j.val) :
    transverse Λ f i j ^ 2 ≤ loss k ^ n * arm betaChi (box s) 0 ^ 2 * arm betaChi (box s) 0 ^ 2 := by
  let e := moveIndex (-i.val) Λ
  have hv (x : ↥Λ) : (e x).val = -i.val + x.val := rfl
  have hm (x : ↥Λ) (r : ℕ) : (e x).val ∈ box r ↔ x.val ∈ move i.val (box r) := by
    rw [hv,← mem_move (Λ := box r) i.val (-i.val + x.val),add_neg_cancel_left]
  have hl {x : Site} (hx : i.val + x ∈ Λ) : x ∈ move (-i.val) Λ := by
    simpa using (mem_move (-i.val) _).mpr hx
  have ha : (e i).val ∈ box s := (hm i s).mpr (in_cube.mpr (by simp))
  rw [transverse_move (-i.val)]
  refine rapid (e i) (e j) hR hk hδ h (p := f ∘ e.symm) (fun x => hp (e.symm x))
    ?_ ha hs (fun x hx => hl (hi ((mem_move _ _).mpr hx))) ?_
  · intro x hx
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact hb a (Finset.mem_sdiff.mpr
      ⟨(hm a _).mp (Finset.mem_sdiff.mp hx).1,mt (hm a _).mpr (Finset.mem_sdiff.mp hx).2⟩)
  intro x hx
  have hu := in_cube.mp (neighbor_ball _ _ hx)
  have hx' : dist (i.val+x) j.val ≤ ((s+1:ℕ):ℝ) := by
    simpa only [hv,add_neg_cancel_left] using (dist_add_left i.val x (e j).val).le.trans hu
  refine Finset.mem_sdiff.mpr ⟨hl (hj (in_cube.mpr hx')),fun hx => ?_⟩
  have hx'' := in_cube.mp ((mem_move i.val _).mpr hx)
  rw [dist_comm] at hx''
  push_cast at hx'
  linarith only [hx',hx'',hd,dist_triangle i.val (i.val+x) j.val]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
