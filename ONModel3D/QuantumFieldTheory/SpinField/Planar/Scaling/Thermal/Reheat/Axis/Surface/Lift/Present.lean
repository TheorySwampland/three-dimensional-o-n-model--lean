module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Stationary
import Mathlib.Tactic.Ring

/-! A vector is represented by a path functional when every strictly
positive heat translate is an ordered word with that shifted value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

def Positive (l : Steps) : Prop := ∀ z ∈ l, 0 < z.1

theorem positive_cons {s : ℝ} {b : Cut} {l : Steps} :
    Positive ((s,b)::l) ↔ 0 < s ∧ Positive l := by
  simp only [Positive, List.forall_mem_cons]

def observeNeg (T : Probe.Traces hm) : Steps → ℝ → Field 2 → ℝ
  | [],_,_ => 1
  | (s,b)::l,t,w =>
    (T.observation b.letter b.pos).value (move (Pi.single 0 (t-s)) w) * observeNeg T l (t-s) w

theorem observe_move (T : Probe.Traces hm) (l : Steps) (s t : ℝ) (w : Field 2) :
    observe T l s (move (Pi.single 0 t) w) = observe T l (s+t) w := by
  induction l generalizing s with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨u,b⟩ := z
    rw [observe,observe,ih,move_add,← Pi.single_add,add_right_comm s u t]

theorem observeNeg_move (T : Probe.Traces hm) (l : Steps) (s t : ℝ) (w : Field 2) :
    observeNeg T l s (move (Pi.single 0 t) w) = observeNeg T l (s+t) w := by
  induction l generalizing s with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨u,b⟩ := z
    rw [observeNeg,observeNeg,ih,move_add,← Pi.single_add,show s-u+t = s+t-u by ring]

theorem heat_add (h : Probe.Clock C Ω) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    C (((s+t:ℝ):ℂ)*Complex.I) = C ((s:ℂ)*Complex.I) * C ((t:ℂ)*Complex.I) := by
  rw [Complex.ofReal_add,add_mul]
  exact h.add (by simpa using hs) (by simpa using ht)

theorem heat_self (h : Probe.Clock C Ω) {s : ℝ} (hs : 0 ≤ s) : IsSelfAdjoint (C ((s:ℂ)*Complex.I)) := by
  rw [IsSelfAdjoint,← h.adjoint (by simpa using hs : 0 ≤ ((s:ℂ)*Complex.I).im)]
  simp

def Presented (T : Probe.Traces hm) (C : ℂ → H →L[ℂ] H) (Ω : H) (B : Cut → H →L[ℂ] H)
    (x : H) (f : Field 2 → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ l : Steps, Positive l ∧ act C B l Ω = C ((t:ℂ)*Complex.I) x ∧
    ∀ w, observe T l 0 w = f (move (Pi.single 0 t) w)

variable {x : H} {f : Field 2 → ℝ}

theorem Presented.heat (hx : Presented T C Ω B x f) (h : Probe.Clock C Ω)
    {s : ℝ} (hs : 0 ≤ s) :
    Presented T C Ω B (C ((s:ℂ)*Complex.I) x) (fun w => f (move (Pi.single 0 s) w)) := by
  intro t ht
  obtain ⟨l,hl,ha,ho⟩ := hx (t+s) (add_pos_of_pos_of_nonneg ht hs)
  refine ⟨l,hl,?_,fun w => ?_⟩
  · rw [ha,heat_add h ht.le hs,mul_apply_eq_comp]
  · dsimp only
    rw [ho,move_add,← Pi.single_add,add_comm t s]

omit [CompleteSpace H] in
theorem Presented.insert (hx : Presented T C Ω B x f) (b : Cut) {s : ℝ} (hs : 0 < s) :
    Presented T C Ω B (B b (C ((s:ℂ)*Complex.I) x))
      (fun w => (T.observation b.letter b.pos).value w * f (move (Pi.single 0 s) w)) := by
  intro t ht
  obtain ⟨l,hl,ha,ho⟩ := hx s hs
  refine ⟨(t,b)::l,positive_cons.mpr ⟨ht,hl⟩,?_,fun w => ?_⟩
  · rw [act,mul_apply_eq_comp,mul_apply_eq_comp,ha]
  · rw [observe,← observe_move,ho,zero_add]

theorem present (h : Probe.Clock C Ω) (T : Probe.Traces hm) (B : Cut → H →L[ℂ] H)
    {l : Steps} (hl : Positive l) : Presented T C Ω B (act C B l Ω) (observe T l 0) := by
  cases l with
  | nil =>
    intro t ht
    refine ⟨[],by simp [Positive],?_,fun _ => rfl⟩
    simp only [act,one_apply_eq_self,h.fixed (by simpa using ht.le : 0 ≤ ((t:ℂ)*Complex.I).im)]
  | cons z l =>
    obtain ⟨s,b⟩ := z
    obtain ⟨hs,hl⟩ := positive_cons.mp hl
    intro t ht
    refine ⟨(t+s,b)::l,positive_cons.mpr ⟨add_pos ht hs,hl⟩,?_,fun w => ?_⟩
    · rw [act,act,heat_add h ht.le hs.le]
      simp only [mul_apply_eq_comp]
    · rw [observe_move,observe,observe,zero_add,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
