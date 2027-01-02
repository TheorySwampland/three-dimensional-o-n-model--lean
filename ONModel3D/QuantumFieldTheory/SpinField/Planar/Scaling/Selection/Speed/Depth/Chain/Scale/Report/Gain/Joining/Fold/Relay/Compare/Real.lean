module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Menu
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Evaluate the real difference of two observed menus on the same physical report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Critical Filter Finset MeasureTheory NonGaussian WordJet PowerSeries TreeJet
open Recovery.Letter (Sensor)
open scoped Classical Topology

attribute [local instance] Panel.finite

variable {A κ : Type} [Fintype A] [Fintype κ]
    {L : ℕ} {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {Y : Panel (↥V → A)} {P : Sensor A 0 L}
    {R T : Menu (↥V → A)} {m n : ℕ} {z : Site}
    {K H M δ ε : ℝ} {O : (↥V → A) → Direction}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : Model (↥V → A)}

theorem real (hν : IsFreeBoundaryState betaChi ν) (hm : Measured P ν Q)
    (hf : ∀ x, coeff 0 (R.value x) = R.observed x)
    (hg : ∀ x, coeff 0 (T.value x) = T.observed x)
    (hr : ∀ a, (R.p a).Uses Y.regionᶜ) (ht : ∀ a, (T.p a).Uses Y.regionᶜ)
    (hy : Y.kernel.Uses Y.region) (z : Site) (g : Y.I → ℝ) :
    Q.mass ((fun x => coeff 0 ((R.value-T.value) x))*discrete Y.kernel g) =
      ∫ σ, (R.reading P z-T.reading P z) σ * Y.kernel.shifted P z g σ ∂ν.toMeasure := by
  have he : (fun x => coeff 0 ((R.value-T.value) x)) = R.observed-T.observed := by
    funext x
    rw [Pi.sub_apply,map_sub,hf,hg,Pi.sub_apply]
  have hs (u v : (↥V → A) → ℝ) : Q.mass (u-v) = Q.mass u-Q.mass v := by
    simp only [Model.mass,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hu := Y.kernel.shifted_bounded P z g
  rw [he,sub_mul,hs,mul_comm R.observed,mul_comm T.observed,Relative.observed_row,
    Relative.observed_row,R.row_eq (z := z) hν hm hr hy disjoint_compl_left,
    T.row_eq (z := z) hν hm ht hy disjoint_compl_left,
    ← integral_sub ((R.bounded.mul hu).integrable ν) ((T.bounded.mul hu).integrable ν)]
  exact integral_congr_ae (.of_forall fun σ => by simp only [Pi.sub_apply,sub_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
