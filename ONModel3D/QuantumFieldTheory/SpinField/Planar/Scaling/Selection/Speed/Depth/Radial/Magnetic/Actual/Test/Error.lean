module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Bias
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Moving

/-! On logarithmic windows the signed reading and the actual law
differ by arbitrarily high powers in the common dual norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test

open Asymptotics Filter Reference Meet Meet.Reading Meet.Clipping Meet.Green Meet.Trajectory

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {p z : ℕ → ℤ → Letters A}
    (Q : ∀ s i, Sample (tests A) (z s i)) (P : ∀ s i, Sample (tests A) (p s i))
    {l : Filter ℕ} {a : ℕ → ℝ} {d : ℕ → ℕ} {C : ℝ}
    (H : ∀ s i, (reports cubes Q p s i).Control (Chain.Scale.Report.weight d 2) C)
    (ha : PositiveScale l a)
    (hr : Reports l a (reports cubes Q p) (Chain.Scale.Report.weight d))

include ha hr in
theorem error (i : Position l a) (m : ℕ) :
    (fun s => corrected (laws Q) H s (i.val s) - laws P s (i.val s)) =O[l]
      fun s => a s ^ m := by
  let k := 2 * (m+1)
  obtain ⟨u,hu,he⟩ := hr.position ha i (show 2 ≤ k by unfold k; omega)
  apply Asymptotics.isBigO_norm_left.mp
  refine Taylor.arbitrary (C := 4 * 3 ^ k * cost (d k * k)) (k := k)
    ha (by unfold k; omega) hu (slow_of_bound ha (isBigO_refl (fun _ => (1:ℝ)) l)) ?_
  filter_upwards [he] with s hs
  refine ⟨norm_nonneg _,?_⟩
  rw [one_mul]
  exact bias (Q s _) (P s _) (H s _) (d k) k hs.1 hs.2

include P H ha hr in
theorem input (i : Position l a) :
    Input l a (fun s => laws P s (i.val s) - laws Q s (i.val s)) := by
  intro ε hε
  have hb := error Q P H ha hr i 1
  simp only [pow_one] at hb
  have ht := hb.trans ((scale_rate ha).trans (rate_mono ha (sub_le_self _ hε.le)))
  exact ((hr.input ha H (laws Q) i ε hε).sub ht).congr_left fun _ =>
    sub_sub_sub_cancel_left _ _ _

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

include P H ha hr in
theorem detector_input (D : Detector A X) (i : Position l a) :
    Input l a (fun s => D.read (p s (i.val s)) - D.read (z s (i.val s))) := by
  intro ε hε
  have hv := input Q P H ha hr i ε hε
  refine (((tests A).cylinders.operator D).isBigO_comp _ l |>.trans hv).congr_left fun s => ?_
  rw [map_sub,Meet.Detection.Cylinders.operator_apply,
    Meet.Detection.Cylinders.operator_apply,laws,laws,Sample.entries_eq,Sample.entries_eq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test
end
