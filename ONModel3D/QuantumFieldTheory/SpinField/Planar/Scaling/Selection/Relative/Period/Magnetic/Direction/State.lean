module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Canonical.Derivative

/-! Restrict the analytic fields to dyadic widths. The state words at
positive order are exactly the state recursion in the strip estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction

open Chart Strip Selection.Scale Filter
open scoped Topology

def width : ℕ → ℝ
  | 0 => 1
  | n+1 => width n / 2

theorem width_pos (n : ℕ) : 0 < width n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact half_pos ih

theorem width_lt (n : ℕ) : width (n+1) < width n := half_lt_self (width_pos n)

theorem width_le (n : ℕ) : width n ≤ 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (width_lt n).le.trans ih

variable {ι G E X : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ → ℝ → X →L[ℝ] X} {o : ℝ → X}
    {P : ℝ → X → G →L[ℝ] E} {Y : ℝ → ℝ → X → G →L[ℝ] X} {J : G ≃L[ℝ] E}
    (e : ι → E) (h : Restricts (T := fun _ => X) o R P Y)
    (hu : ∀ a b, 0 < a → a < b → b ≤ 1 →
      AnalyticAt ℝ (response (T := fun _ => X) J P Y b a) (o a))

def normalized : Direction ι X where
  point n := o (width n)
  relax n := R (width (n+1)) (width n)
  column n i x := response (T := fun _ => X) J P Y (width n) (width (n+1)) x (e i)
  base n := h.center _ _ (width_pos _) (width_lt _) (width_le _)
  analytic n i := ((ContinuousLinearMap.apply ℝ X (e i)).analyticAt _).comp
    (hu _ _ (width_pos _) (width_lt _) (width_le _))
  compatible n i := by
    filter_upwards [h.coordinate _ _ (width_pos (n+2)) (width_lt _) (width_le _),
      h.source _ _ _ (width_pos (n+2)) (width_lt _) (width_lt _) (width_le _),
      h.target _ _ _ (width_pos (n+2)) (width_lt _) (width_lt _) (width_le _)] with x hp hs ht
    exact congrArg₂ (fun (f : G →L[ℝ] X) g => f (back J g (e i))) (ht.trans hs.symm) hp.symm

variable [CompleteSpace X]

theorem stateWord_eq (k m : ℕ) (hm : 0 < m) (w : Fin m → ι) :
    (normalized e h hu).stateWord k m w =
      state (directions (T := fun _ => X) o (response J P Y) e) (width k) m w := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    obtain _|m := m
    · exact (Nat.lt_irrefl _ hm).elim
    let d := normalized e h hu
    have ht : tensor (d.column k (w 0)) (d.point (k+1)) =
        directions (T := fun _ => X) o (response J P Y) e (width (k+1)) (width k) (w 0) :=
      funext fun t => tensor_target (hu _ _ (width_pos (k+1)) (width_lt _) (width_le _))
        (ContinuousLinearMap.apply ℝ X (e (w 0))) t
    rw [stateWord,List.ofFn_succ,d.read_id,d.read_expand (d.analytic k (w 0)),ht,Strip.half]
    exact Strip.congr _ _ _ _ _ fun j hj hj' => ih j (by omega) (k+1) hj

theorem derivatives_eq {f : X → ℂ} (hf : AnalyticAt ℝ f (o 1)) (w : List ι) :
    Canonical.derivatives (T := fun _ => X) o J P Y e f w =
      (normalized e h hu).read 0 f w := by
  let d := normalized e h hu
  have he : d.read 0 f (List.ofFn w.get) = d.read 0 f w := by rw [List.ofFn_get]
  rw [← he,d.read_expand hf,Canonical.derivatives,measured]
  exact (Strip.congr _ _ _ _ _ fun j hj _ => stateWord_eq e h hu 0 j hj).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction
end
