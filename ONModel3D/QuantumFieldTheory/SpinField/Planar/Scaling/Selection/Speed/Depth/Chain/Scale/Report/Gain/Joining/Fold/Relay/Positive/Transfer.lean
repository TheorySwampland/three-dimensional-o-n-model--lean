module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Project

/-! Test the local transfer and the signed stability on a larger
observation box. The local comparison only sees the three indicated
kernels, including the one-point exterior experiment. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive.Pull

open Finset PowerSeries WordJet TreeJet Reference
open scoped Classical

variable {A I J O X : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype O]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {S Z : Finset Site}
    {h : S ⊆ Z} {k s : ℕ} {n : ℤ} {r δ η : ℝ}
    {U : ℤ → Expansion ℕ A X} {x : X}
    {T : Kernel (↥S → A) J} {V : Kernel (↥S → A) I} {P : Kernel (↥S → A) O}
    {T' : Kernel (↥Z → A) J} {V' : Kernel (↥Z → A) I} {P' : Kernel (↥Z → A) O}

omit [Fintype A] in
theorem triple (ht : Pull h T T') (hv : Pull h V V') (hp : Pull h P P') :
    Pull h (joint T V P) (joint T' V' P') := by
  intro w
  simp only [joint,ht w,hv w,hp w]

omit [Fintype A] in
theorem empty (h : S ⊆ Z) :
    Pull h (Expense.empty (↥S → A)) (Expense.empty (↥Z → A)) := fun _ => rfl

variable (hb : Baseline U s n) (hc : Consistent U s n) (x : X)

local notation "Q" => table hb S x
local notation "W" => table hb Z x

include hc

theorem faithful (ht : Pull h T T') (hs : (W).Faithful T' k r δ η) :
    (Q).Faithful T k r δ η := by
  intro u M hM hu
  have he := hs u M hM hu
  rw [Model.measured]
  rw [Model.measured,ht.fare hb hc x] at he
  simpa only [Model.mean,ht.charge hb hc x,ht.tilt hb hc x] using he

theorem accurate (ht : Pull h T T') (hv : Pull h V V') (hp : Pull h P P')
    (ha : (W).Accurate T' V' P' k r δ η) : (Q).Accurate T V P k r δ η := by
  unfold Model.Accurate at ha ⊢
  refine le_trans (le_of_eq ?_) ha
  refine sum_congr rfl fun z _ => ?_
  have hj := ht.triple hv hp
  have hg : (W).charge (joint T' V' P') = (Q).charge (joint T V P) :=
    funext (hj.charge hb hc x)
  have he : (W).tilt (joint T' V' P') = (Q).tilt (joint T V P) :=
    funext (hj.tilt hb hc x)
  have hi : (W).independent T' V' P' = (Q).independent T V P := by
    funext i
    rw [Model.independent,Model.independent,ht.charge hb hc x,
      (ht.join hv).charge hb hc x,(ht.join hp).charge hb hc x]
  simp only [Model.discrepancy,hg,he,hi,ht.tilt hb hc x,(ht.join hv).tilt hb hc x,
    (ht.join hp).tilt hb hc x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive.Pull
