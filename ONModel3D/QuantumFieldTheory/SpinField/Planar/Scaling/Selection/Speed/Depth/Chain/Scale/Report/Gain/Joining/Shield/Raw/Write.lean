module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Reading

/-! A single disclosure overwrites only the new record. On actual
samples it agrees with the posterior update, and on a common input
it leaves both new records equal. -/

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

variable {P : Panel T W} {J : T → (Pattern 2 Λ × W) → ℝ} {a b : (Pattern 2 Λ × W)}
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {u : Reading (Pattern 2 Λ × W)}

structure Write (P : Panel T W) (D : Evidence W) (s : State T) (x : (Pattern 2 Λ × W))
    (i : T) (u : Reading (Pattern 2 Λ × W)) where
  put : (Pattern 2 Λ × W) → (Pattern 2 Λ × W)
  measurable : Measurable put
  old : ∀ z, (P.stage D s).same x (put z)
  correct : ∀ z, (P.stage D s).same x z → (P.one i).same z (put z)
  constant : ∀ z t, u.view z = u.view t → (P.one i).same (put z) (put t)

namespace Write

variable (q : Write P D s x i u) (w : Weight Λ W)

def kernel := (w.posterior (P.stage D (update s i .agree))).comap q.put q.measurable

instance : IsMarkovKernel (q.kernel w) := by unfold kernel; infer_instance

theorem stable (hi : s i = .fresh) :
    q.kernel w ∘ₘ w.posterior (P.stage D s) x = w.posterior (P.stage D s) x := by
  refine Eq.trans (Measure.comp_congr ?_) (w.keep (P.adds D hi .agree) x)
  filter_upwards [w.stay (P.stage D s) x] with z hz
  exact w.same _ (P.updated hi |>.mpr
    ⟨(q.old z).symm.trans hz,(q.correct z hz).symm⟩)

theorem depends (hi : s i = .fresh) (z t : (Pattern 2 Λ × W)) (he : u.view z = u.view t) :
    q.kernel w z = q.kernel w t :=
  w.same _ ((P.updated hi).mpr ⟨(q.old z).symm.trans (q.old t),q.constant z t he⟩)

end Write

theorem single (h : Pair P J D F a b s x y) (he : Exposes P J)
    (w : Weight Λ W) (hi : s i = .fresh) (l : Write P D s x i u) (r : Write P F s y i u)
    (hu : ∀ z, (P.one i).same (l.put z) (r.put z)) :
    March.Single (live P J w D F a b) s i
      (w.posterior (P.stage D s) x) (w.posterior (P.stage F s) y)
      u.view (l.kernel w) (r.kernel w) where
  reveal := ⟨l.stable w hi,r.stable w hi⟩
  same := r.depends w hi
  equal z := ⟨l.put z,r.put z,h.step he (l.old _) (r.old _) (fun _ => hu z) (by simp),rfl,rfl⟩
  other z t := by
    have hv : P.item i .agree = P.item i .first := rfl
    refine ⟨l.put z,r.put t,h.step he (l.old _) (r.old _) (by simp) (by simp),?_,?_⟩
    · rw [← P.same_entry D s i hv]
      rfl
    rw [← P.same_entry F s i hv]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
