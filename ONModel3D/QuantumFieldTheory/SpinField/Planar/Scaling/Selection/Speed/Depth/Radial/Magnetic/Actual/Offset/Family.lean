module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Strong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common first-moment loss for a moving family of local
tests. The displacement allowance is chosen after the input moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u : ℕ} {hν : IsFreeBoundaryState betaChi ν}

def Family (l : Filter ℕ) (L R : ℕ → ℕ) (q : ℕ → ℕ → Letters A) (V : Rows A X S) : Prop :=
  ∃ u : ℕ, ∀ t : ℕ, ∃ k : ℕ, 2 ≤ k ∧ ∀ B : ℕ, ∀ δ > (0:ℝ),
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i, Near B (L s) (R s) i →
      Local (q s i) k t u B (L s) (gain δ (L s)) (V s x i)

namespace Family

theorem zero :
    Family (X := X) l L R q (fun s _ _ => (0 : Reverse.Row A (S s))) := by
  refine ⟨0,fun _ => ⟨2,le_rfl,fun B δ _ => .of_forall fun s _ _ i _ => ?_⟩⟩
  intro n _ v _ h f a T _ hf
  rw [LinearMap.zero_apply,abs_zero]
  exact mul_nonneg (gain_pos ..).le hf.scale

theorem add (h : Family l L R q V) (g : Family l L R q W) (hl : Tendsto L l atTop) :
    Family l L R q (fun s x i => V s x i + W s x i) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,g⟩ := g
  refine ⟨max u v,fun t => ?_⟩
  obtain ⟨k,hk,h⟩ := h t
  obtain ⟨j,_,g⟩ := g t
  refine ⟨max k j,hk.trans (le_max_left ..),fun B δ hδ => ?_⟩
  filter_upwards [h B _ (half_pos hδ),g B _ (half_pos hδ),
    hl.eventually (gain_later 2 (half_lt_self hδ))] with s hs gs hi x hx i hu
  rw [two_mul] at hi
  have h₁ := (hs x hx i hu).mono (le_max_left k j) (le_max_left u v) le_rfl le_rfl
  have h₂ := (gs x hx i hu).mono (le_max_right k j) (le_max_right u v) le_rfl le_rfl
  exact (h₁.add h₂).mono le_rfl le_rfl le_rfl hi

theorem scale (h : Family l L R q V) (hl : Tendsto L l atTop) (c : ℝ) :
    Family l L R q (fun s x i => c • V s x i) := by
  obtain ⟨u,h⟩ := h
  refine ⟨u,fun t => ?_⟩
  obtain ⟨k,hk,h⟩ := h t
  refine ⟨k,hk,fun B δ hδ => ?_⟩
  filter_upwards [h B _ (half_pos hδ),hl.eventually (gain_later |c| (half_lt_self hδ))]
    with s hs hi x hx i hu
  exact ((hs x hx i hu).scale c).mono le_rfl le_rfl le_rfl hi

open Finset

theorem sum {I : Type} {J : Finset I} {U : I → Rows A X S}
    (hl : Tendsto L l atTop) (h : ∀ j ∈ J, Family l L R q (U j)) :
    Family l L R q (fun s x i => ∑ j ∈ J, U j s x i) := by
  induction J using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Family.zero (X := X) (S := S) (l := l)
      (L := L) (R := R) (q := q))
  | @insert i J hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj)) hl

theorem shift (h : Family l L R q V) (hl : Tendsto L l atTop) :
    Family l L R (Jet.following q) (fun s x i => V s x (i+1)) := by
  obtain ⟨u,h⟩ := h
  refine ⟨u,fun t => ?_⟩
  obtain ⟨k,hk,h⟩ := h t
  refine ⟨k,hk,fun B δ hδ => ?_⟩
  filter_upwards [h (B+1) δ hδ,hl.eventually_ge_atTop 1] with s hs hl x hx i hi
  exact (hs x hx (i+1) (hi.next hl)).mono le_rfl le_rfl (Nat.le_succ _) le_rfl

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
