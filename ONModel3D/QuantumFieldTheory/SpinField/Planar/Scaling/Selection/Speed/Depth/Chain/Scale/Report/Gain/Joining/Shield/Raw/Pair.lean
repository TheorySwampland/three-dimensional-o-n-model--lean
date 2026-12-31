module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Panel

/-! A pair of disclosed histories records only what must still be
shared. An observed hit remains certain in at least one of the two
posteriors, even after further disclosures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} {Λ : Finset Site}

open Function
open Sweep (State Status start exposed)
variable {T : Type} [Fintype T] {i j : T} {s : State T} {v : Status}
    {x y x' y' : (Pattern 2 Λ × W)} {D F : Evidence W}

variable {P : Panel T W} {J : T → (Pattern 2 Λ × W) → ℝ}

structure Pair (P : Panel T W) (J : T → (Pattern 2 Λ × W) → ℝ) (D F : Evidence W)
    (a b : (Pattern 2 Λ × W)) (s : State T) (x y : (Pattern 2 Λ × W)) : Prop where
  left : D.same a x
  right : F.same b y
  common : ∀ i, s i = .agree → (P.one i).same x y
  hit : ∀ i, s i = .hit → J i x = 1 ∨ J i y = 1

variable {a b : (Pattern 2 Λ × W)}

structure Exposes (P : Panel T W) (J : T → (Pattern 2 Λ × W) → ℝ) : Prop where
  binary : ∀ i x, J i x = 0 ∨ J i x = 1
  fixed : ∀ i x y, (P.all i).same x y → J i x = J i y

namespace Pair

omit [Fintype T] in
theorem initial (P : Panel T W) (J : T → (Pattern 2 Λ × W) → ℝ) (D F : Evidence W) (a b : (Pattern 2 Λ × W)) :
    Pair P J D F a b (start T) a b :=
  ⟨D.self _,F.self _,by simp [start],by simp [start]⟩

theorem step (h : Pair P J D F a b s x y) (he : Exposes P J)
    (hl : (P.stage D s).same x x') (hr : (P.stage F s).same y y')
    (hc : v = .agree → (P.one i).same x' y')
    (hh : v = .hit → J i x' = 1 ∨ J i y' = 1) :
    Pair P J D F a b (update s i v) x' y' := by
  obtain ⟨ha,hl⟩ := P.stage_same.mp hl
  obtain ⟨hb,hr⟩ := P.stage_same.mp hr
  refine ⟨h.left.trans ha,h.right.trans hb,?_,?_⟩
  · intro j hj
    by_cases hn : j = i
    · subst j
      exact hc (by simpa only [update_self] using hj)
    rw [update_of_ne hn] at hj
    have hu := hl j
    have hv := hr j
    rw [hj] at hu hv
    exact hu.symm.trans ((h.common j hj).trans hv)
  intro j hj
  by_cases hn : j = i
  · subst j
    exact hh (by simpa only [update_self] using hj)
  rw [update_of_ne hn] at hj
  have hu := hl j
  have hv := hr j
  rw [hj] at hu hv
  rw [← he.fixed j x x' hu,← he.fixed j y y' hv]
  exact h.hit j hj

theorem bulk (h : Pair P J D F a b s x y) (he : Exposes P J)
    (hl : (P.stage D s).same x x') (hr : (P.stage F s).same y y') (i : T) :
    Pair P J D F a b (update s i (March.label (J i) x' y')) x' y' := by
  refine h.step he hl hr ?_ ?_
  · unfold March.label
    split <;> simp
  intro hv
  rcases he.binary i x' with h₁|h₁
  · rcases he.binary i y' with h₂|h₂
    · simp [March.label,h₁,h₂] at hv
    exact .inr h₂
  exact .inl h₁

variable [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

theorem seen (h : Pair P J D F a b s x y) (he : Exposes P J)
    (w : Weight Λ W) :
    Sweep.Seen s J (w.posterior (P.stage D s) x) (w.posterior (P.stage F s) y) := by
  intro i hi
  rcases h.hit i hi with hl|hr
  · left
    filter_upwards [w.stay (P.stage D s) x] with z hz
    have ha := (P.records D s i).same hz
    rw [hi] at ha
    exact (he.fixed i x z ha).symm.trans hl
  right
  filter_upwards [w.stay (P.stage F s) y] with z hz
  have ha := (P.records F s i).same hz
  rw [hi] at ha
  exact (he.fixed i y z ha).symm.trans hr

end Pair

variable [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

def live (P : Panel T W) (J : T → (Pattern 2 Λ × W) → ℝ) (w : Weight Λ W) (D F : Evidence W)
    (a b : (Pattern 2 Λ × W)) : Sweep.Live T (Pattern 2 Λ × W) :=
  fun s μ ν => ∃ x y, Pair P J D F a b s x y ∧
    μ = w.posterior (P.stage D s) x ∧ ν = w.posterior (P.stage F s) y

theorem live_start (P : Panel T W) (J : T → (Pattern 2 Λ × W) → ℝ) (w : Weight Λ W) (D F : Evidence W)
    (a b : (Pattern 2 Λ × W)) :
    live P J w D F a b (start T) (w.posterior D a) (w.posterior F b) :=
  ⟨a,b,Pair.initial ..,by rw [P.stage_start],by rw [P.stage_start]⟩

theorem bulk (h : Pair P J D F a b s x y) (he : Exposes P J)
    (w : Weight Λ W) (hi : s i = .fresh) :
    March.BulkStep (live P J w D F a b) s i
      (w.posterior (P.stage D s) x) (w.posterior (P.stage F s) y) J := by
  refine ⟨w.posterior (P.stage D (update s i .second)),
    w.posterior (P.stage F (update s i .second)),inferInstance,inferInstance,
    ⟨w.keep (P.adds D hi _) x,w.keep (P.adds F hi _) y⟩,?_⟩
  filter_upwards [w.stay (P.stage D s) x] with z hz
  filter_upwards [w.stay (P.stage F s) y] with u hu
  have ht : P.item i .second = P.item i (March.label (J i) z u) := by
    unfold March.label
    split <;> rfl
  exact ⟨z,u,h.bulk he hz hu i,by rw [P.same_entry D s i ht],by rw [P.same_entry F s i ht]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
