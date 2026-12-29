module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree.Rule

/-! Identify the terminal law and posterior by their integrals on
increasing finite boxes. Both sides use the same flattened private
rule, so no new predictor estimates are required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference Meet MeasureTheory Filter Stress Critical
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extent grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} {a Δ : ℝ}

open Reading Reading.Orbit

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} (hk : K.push q = q)

include hk in
theorem stationary_tree (hc : Mixing.Interior K) {t : ℕ}
    {J : Channel (width (extent m t)) A} (hi : Mixing.Interior J)
    (he : Terminal.rule hi = Tree.power (Terminal.rule hc) t) :
    J.push q = q := by
  have ho := (Terminal.output hc hk).iterate t
  rw [← he] at ho
  have hp : Tree.Output (Terminal.rule hi) q.toMeasure (J.push q).toMeasure :=
    Tree.Output.of_report (.of_forall fun N v => J.entries_push q (box N) v)
  exact Subtype.ext (hp.eq.symm.trans ho.eq)

theorem posterior_tree (hc : Mixing.Interior K) {t : ℕ}
    {J : Channel (width (extent m t)) A} (hi : Mixing.Interior J)
    (he : Terminal.rule hi = Tree.power (Terminal.rule hc) t) (hj : J.push q = q)
    (f : Hilbert q) :
    (Orbit.step hk ^ (t+1)) f = Orbit.step hj f := by
  let P := (Orbit.step hk ^ (t+1)) f
  let Z := Orbit.step hj f
  have hP := (Lp.memLp P).integrable (by norm_num)
  have hZ := (Lp.memLp Z).integrable (by norm_num)
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _ hP hZ fun S hs _ => ?_)
  refine Tree.alignment measurable_id measurable_id hP hZ ?_ S hs
  have hp := Tree.Adjoint.iterate (G := fun i => ⇑((Orbit.step hk ^ i) f))
    (Terminal.iterates hc hk f) t
  rw [pow_zero,one_apply_eq_self,← he] at hp
  filter_upwards [hp,Terminal.adjoint hi hj f] with n hp hz v
  exact (hp v).trans (hz v).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
