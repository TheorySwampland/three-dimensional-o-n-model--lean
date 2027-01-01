module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Measure

/-! Record the strict containment relation by a finite table.
Every stage of the actual cut program depends on that table only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open QFTInfra.Foundation (radius)
open MeasureTheory

namespace Borel

variable {K : Kernel 2} {δ : ℝ} {X : Type} [MeasurableSpace X]
    {κ : Type} [Fintype κ] {s : Diagram.Shape}

open Diagram (Branch BranchInside first last)

abbrev Order (s : Diagram.Shape) := Branch s → Branch s → Bool

def order (A B : ℝ) (x : Diagram.Data s) : Order s :=
  fun i j => if BranchInside A B x i j then true else false

theorem order_borel (A B : ℝ) (s : Diagram.Shape) : Measurable (order (s := s) A B) := by
  have hm (i : Diagram.Node s) : Measurable (fun x : Diagram.Data s => Diagram.lower A B x i) := by
    cases i with
    | inl i => exact measurable_const
    | inr u => exact ((measurable_pi_apply (.inr u)).comp (Diagram.measurable_size B)).div_const _
  have hc (i : Branch s) : Measurable (fun x : Diagram.Data s => Diagram.center x (Diagram.first i)) :=
    (measurable_pi_apply _).comp Diagram.measurable_center
  have hr : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have hd := hr.measurable.comp ((hc i).sub (hc j))
  have hu : Measurable (fun x : Diagram.Data s => Diagram.outer A B x i) :=
    measurable_const.mul ((measurable_pi_apply (Diagram.last i)).comp (Diagram.measurable_size B))
  exact Measurable.ite (measurableSet_lt (hd.add hu) (hm (Diagram.first j)))
    measurable_const measurable_const

open Diagram.Forest (children roots IsParent)

theorem invariant {α β : Type} (d : Cut.Scheme s α β κ) {A B : ℝ} {x y : Diagram.Data s}
    (he : order A B x = order A B y) :
    d.program A B x = d.program A B y := by
  have hm (i j) : BranchInside A B x i j ↔ BranchInside A B y i j := by
    have hh := congrFun (congrFun he i) j
    by_cases hx : BranchInside A B x i j
    · simpa [order,hx] using hh
    simpa [order,hx] using hh
  have ha (p : Option (Branch s)) : children A B x univ p = children A B y univ p := by
    ext i
    cases p <;> simp only [Diagram.Forest.mem_children,IsParent,hm]
  have hs (n) : d.build A B x n = d.build A B y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext i
      cases i with
      | inl _ => rfl
      | inr i => simp only [Cut.Scheme.build,Cut.Scheme.step,ha,ih]
  rw [Cut.Scheme.program,Cut.Scheme.program,roots,roots,ha,
    Cut.Scheme.branch,Cut.Scheme.branch,hs]

theorem by_order {T : Type*} {A B : ℝ} {v : X → Diagram.Data s}
    (hv : Measurable v) (P : Diagram.Data s → T)
    (he : ∀ {a b}, order A B a = order A B b → P a = P b)
    (f : T → X → ℝ) (hf : ∀ t, Measurable (f t)) :
    Measurable fun x => f (P (v x)) x := by
  let t := order (s := s) A B
  let g (q : Order s) := if h : ∃ a, t a = q then f (P h.choose) else fun _ => 0
  have hg : Measurable (fun q : Order s × X => g q.1 q.2) := by
    refine measurable_from_prod_countable_right fun i => ?_
    change Measurable (g i)
    unfold g
    split
    · exact hf _
    exact measurable_const
  have hh : (fun x => f (P (v x)) x) =
      (fun q : Order s × X => g q.1 q.2) ∘ (fun x => (t (v x),x)) := by
    funext x
    have h : ∃ a, t a = t (v x) := ⟨v x,rfl⟩
    change _ = g (t (v x)) x
    unfold g
    rw [dite_eq_left h,he h.choose_spec]
  rw [hh]
  exact hg.comp (((order_borel A B _).comp hv).prodMk measurable_id)

set_option maxHeartbeats 1300000 in
theorem varying (h : (magneticExtension K).IsConformal (fun _ => δ))
    {α β : Type} {y : X → α → Leg} (hy : ∀ i, Measurable (fun x => y x i))
    (d : β → ℝ) (scheme : Cut.Scheme s α β κ) (A B : ℝ)
    {v : X → Diagram.Data s} (hv : Measurable v) :
    Measurable (fun x => Grade.law K δ (Source.value (Grade.law K δ)
      (token ℝ ∘ y x) d (scheme.program A B (v x)))) := by
  have h₀ : ∀ {a b}, order A B a = order A B b → scheme.program A B a = scheme.program A B b :=
    fun {a b} he => invariant (A := A) (B := B) (x := a) (y := b) scheme he
  have h₁ := by_order (T := Cut.Program α β) (A := A) (B := B) hv (scheme.program A B) h₀
    (fun P x => Grade.law K δ (Source.value (Grade.law K δ) (token ℝ ∘ y x) d P))
    (fun P => Borel.finish h hy d P)
  exact h₁

end Borel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
