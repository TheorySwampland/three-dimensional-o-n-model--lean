module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear

/-! A signed compact test is the difference of two windows on the
same open set. Extend the positive list first, then exchange the signs
by complex conjugation and apply the same argument again. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Critical Collision QFTInfra.Foundation

variable {μ η : FieldLaw 2} {D : Set (Point 2)} {T : RealTest →ₗ[ℝ] RealTest}

private theorem extend_left (hm : RegularLaw μ) (hn : RegularLaw η) (ho : IsOpen D)
    (P N : List RealTest) (hp : ∀ f ∈ P, HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ D)
    (he : ∀ R : List RealTest, (∀ f ∈ R, Local.Inside D f) →
      moment μ R N = moment η (R.map T) (N.map T)) :
    moment μ P N = moment η (P.map T) (N.map T) := by
  suffices ∀ R : List RealTest, (∀ f ∈ R, Local.Inside D f) →
      moment μ (P ++ R) N = moment η ((P ++ R).map T) (N.map T) by
    simpa only [List.append_nil] using this [] (by simp)
  induction P with
  | nil => exact he
  | cons f P ih =>
    intro R hR
    obtain ⟨hf,hs⟩ := hp f List.mem_cons_self
    obtain ⟨u,v,hu,hv,heq⟩ := decompose ho hf hs
    have add (w : RealTest) (hw : Local.Inside D w) :
        moment μ (w :: (P ++ R)) N = moment η (T w :: (P ++ R).map T) (N.map T) := by
      have hr := ih (fun g hg => hp g (List.mem_cons_of_mem _ hg)) (w :: R)
        (List.forall_mem_cons.mpr ⟨hw,hR⟩)
      have hperm : (P ++ w :: R).Perm (w :: (P ++ R)) := List.perm_middle
      rw [moment_perm_left μ hperm, moment_perm_left η (hperm.map T)] at hr
      exact hr
    have ha := add u hu
    rw [← (eq_sub_iff_add_eq.mp heq), moment_add_left hm.products, map_add,
      moment_add_left hn.products, add v hv] at ha
    exact add_right_cancel ha

theorem Words.signed (he : Words μ η D T) (hm : RegularLaw μ) (hn : RegularLaw η)
    (ho : IsOpen D) (P N : List RealTest)
    (hp : ∀ f ∈ P, HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ D)
    (hq : ∀ f ∈ N, HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ D) :
    moment μ P N = moment η (P.map T) (N.map T) := by
  refine extend_left hm hn ho P N hp fun R hR => ?_
  rw [moment_swap μ, moment_swap η]
  refine congrArg _ (extend_left hm hn ho N R hq fun Q hQ => ?_)
  rw [moment_swap μ, moment_swap η, he R Q hR hQ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify
