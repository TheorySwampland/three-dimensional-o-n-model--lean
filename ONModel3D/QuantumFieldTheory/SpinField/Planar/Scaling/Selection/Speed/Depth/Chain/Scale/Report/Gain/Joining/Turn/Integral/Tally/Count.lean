module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Probe
import Mathlib.Tactic.Ring

/-! A comparison of count integrals on the measured forms themselves. No summability or stationarity is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally

open Network Network.Flow MeasureTheory
open Network.Flow.Frame (unit)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {W : Flow.Family → ℝ}
    {o : F.Tables} {P : Type} [MeasurableSpace P]
    {i j : Fin F.ends.count} {c b : Fin 2}

def Paid (X : F.Quantity o (P × ℕ)) (C : Weight P) (p : P) : Prop :=
  ∀ n, Weight.trim X.weight (C.pull Prod.fst measurable_fst) (fun z => F.puff z.2)
    F.bound (p,n) = F.puff n

theorem count {X Y : F.Quantity o (P × ℕ)} {C : Weight P} {p q : P}
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    (hp : Paid X C p) (hq : Paid Y C q) (r : ℝ)
    (he : ∀ n, X.form W (p,n) = r * Y.form W (q,n)) :
    (F.tally X C G hG).form W p = r * (F.tally Y C G hG).form W q := by
  let term (S : F.Quantity o (P × ℕ)) (a : P) (n : ℕ) := (1/2:ℝ)^n *
    (Weight.trim S.weight (C.pull Prod.fst measurable_fst) (fun z => F.puff z.2)
      F.bound (a,n) * S.form W (a,n) * G.form W n)
  change (∫ n, term X p n ∂Measure.count) = r * ∫ n, term Y q n ∂Measure.count
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun n => ?_)
  dsimp only [term]
  rw [hp n,hq n,he n]
  ring

theorem diagram (σ : P × ℕ → Flow.Family) (hσ : Measurable σ)
    (C : Weight P) (p : P) (hc : 0 ≤ C.size p)
    (h : ∀ n, |F.puff n| * F.fee (σ (p,n)) ≤ F.bound * C.amp p) :
    Paid (F.read o σ hσ) C p := by
  intro n
  exact Weight.trim_diagram F.ratio.property F.cost_pos hσ
    (c := C.pull Prod.fst measurable_fst) (u := fun p => F.puff p.2) (p := (p,n)) hc (h n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally
end
