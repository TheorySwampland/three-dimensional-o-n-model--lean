module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Stable
import Mathlib.Tactic.Linarith

/-! Invert the formal and predicted Gram matrices separately. The
prediction is close to the true target, while the formal constant term
is controlled at the initial point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Wall

open PowerSeries Meet
open scoped Classical

variable {α β κ : Type} [Fintype κ] [DecidableEq κ]
    {W : Wall α β κ} {u : Multiset α → Graph.Slot} {V : Matrix κ κ ℝ}
    {L : ℕ} {H K M δ : ℝ}

def template (W : Wall α β κ) (u : Multiset α → Graph.Slot) (V : Matrix κ κ ℝ) :
    Graph.Template κ where
  matrix := W.matrix C (fun w => (u w).series)
  initial := (Arm.inverse (W.matrix C (fun w => (u w).series))).map (coeff 0)
  prediction := W.matrix (RingHom.id ℝ) (fun w => (u w).prediction)
  actual := W.matrix (RingHom.id ℝ) (fun w => (u w).actual)
  inverse := Arm.inverse (W.matrix C (fun w => (u w).series))
  predictedInverse :=
    (Arm.inverse (W.matrix C (fun w => C (u w).prediction))).map (coeff 0)
  actualInverse := V

omit [Fintype κ] [DecidableEq κ] in
theorem Bounded.average (hw : W.Bounded L H) (hK : 1 ≤ K)
    (hM : cost L H K ≤ M)
    (he : W.Checks (fun w => 1 ≤ (u w).cost ∧ Graph.Charge (u w) K (w.card+1)))
    (i j : κ) :
    (((W.outside i).mul (W.inside j)).average u).Bounded M := by
  apply ((hw.outside i).mul (hw.inside j)).average hK
  · rw [← sq]
    exact hM
  exact fun z => ⟨(he i j z).1,(he i j z).2.weight⟩

theorem entry_average (W : Wall α β κ) (u : Multiset α → Graph.Slot)
    (V : Matrix κ κ ℝ) (M : ℝ) (i j : κ) :
    (((W.outside i).mul (W.inside j)).average u).slot M =
      (W.template u V).entry M i j :=
  Program.average_eq ..

theorem Exact.regular (h : W.Exact (fun w => (u w).actual) V)
    (hs : W.Stable (fun w => (u w).series)) (hw : W.Bounded L H)
    (hδ : 0 ≤ δ) (hp : W.Checks (fun w => |(u w).actual - (u w).prediction| ≤ δ))
    (hsmall : δ * feeAt κ L H 1 ≤ 1) (hM : 4 ≤ M) :
    (W.template u V).Regular M := by
  let f := fun w => (C (u w).prediction : PowerSeries ℝ)
  have he : W.Approximates f (fun w => (u w).actual) 1 δ := by
    intro i j z
    rw [one_pow,mul_one,abs_sub_comm]
    simpa only [f,coeff_zero_eq_constantCoeff_apply,constantCoeff_C] using hp i j z
  have ht := (h.stable hw le_rfl hδ he hsmall).1
  have hx := ht.2.1
  rw [matrix_zero] at hx
  refine ⟨by linarith only [hM],hs.1,hs.2.1,?_,h.right,
    fun i j => (hs.2.2 i j).trans hM,fun i j => (ht.2.2 i j).trans hM,
    fun i j => (h.bound i j).trans (by linarith only [hM])⟩
  change (Arm.inverse (W.matrix C f)).map (coeff 0) *
    W.matrix (RingHom.id ℝ) (fun w => (u w).prediction) = 1
  simpa only [f,coeff_zero_eq_constantCoeff_apply,constantCoeff_C] using hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Wall
end
