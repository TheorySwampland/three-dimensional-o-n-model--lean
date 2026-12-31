module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Setup

/-! A limit of invariant canonical layers is invariant under the full
cubic group of the fixed letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test Row normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}

open Chain.Scale.Report.Gain.Carrier (Decays canon canon_hasSum layer_size)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open Critical
open scoped RealInnerProductSpace
variable {Q : FieldLaw 2} {Δ : ℝ} (v : Model Q Δ m A)

open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Chain.Scale.Report.Gain.Carrier.Feedback (expand_one)
open Chain.Scale.Report.Gain.Carrier.Contact (canon_tendsto follows_expand)

theorem carry_pattern (g : Group3) (n : ℕ) (y : Word A n) :
    carryWord v.U.letter g n (v.U.pattern g n y) = y := by
  funext i
  change v.U.letter g ((v.U.letter g).symm (y (v.U.index g n ((digit g.1 n).symm i)))) = y i
  rw [Equiv.apply_symm_apply]
  refine congrArg y ?_
  apply Subtype.ext
  change v.U.site g ((digit g.1 n).symm i).val = i.val
  rw [v.sites]
  exact congrArg Subtype.val ((digit g.1 n).apply_symm_apply i)

theorem fixed_layer {H : Update.Layers A} (hh : Update.Invariant v.U.letter H)
    (g : Group3) (r : ℕ) :
    v.U.operator g ((Hilbert.tests v.q).expand (box r) (H r)) =
      (Hilbert.tests v.q).expand (box r) (H r) := by
  have he := Meet.Terminal.evaluate_word v.q (box r) (H r)
  refine Lp.ext ((v.U.operator_ae g _).trans
    (((v.U.preserves g).quasiMeasurePreserving.ae_eq_comp he).trans
      (EventuallyEq.trans ?_ he.symm)))
  refine .of_forall fun w => ?_
  change H r ((box r).restrict (v.U.act g w)) = H r ((box r).restrict w)
  rw [v.U.restrict_act,← hh r g (v.U.pattern g r _),carry_pattern]

theorem symmetric [l.NeBot] (hp : Words l p v.q)
    (h₀ : ∀ i S x, 0 < entries (p i) S x)
    {V : ∀ i, Hilbert (p i)} {x : regular v.fixed} (h : Follows l p v.q V x.val)
    (hz : ∀ᶠ i in l, ⟪(Hilbert.tests (p i)).one,V i⟫ = 0)
    (hs : ∀ᶠ i in l, Update.Invariant v.U.letter (canon (h₀ i) (V i)))
    (hd : 0 < d) (hb : Decays v.q 2 d C (canon (model_positive v) x.val)) :
    x ∈ v.U.Sym v.fixed := by
  refine ⟨?_,fun g => Subtype.ext ?_⟩
  · have h₁ : Follows l p v.q (fun i => (Hilbert.tests (p i)).one) (Hilbert.tests v.q).one := by
      have ht := follows_expand (l := l) (p := p) (q := v.q) (S := ∅)
        (F := fun _ _ => 1) (G := fun _ => 1) fun _ => tendsto_const_nhds
      simpa only [expand_one] using ht
    exact tendsto_nhds_unique (h₁.inner hp h) (tendsto_const_nhds.congr' (hz.mono fun i hi => hi.symm))
  have hu : Update.Invariant v.U.letter (canon (model_positive v) x.val) := by
    intro r a y
    have ht := canon_tendsto h₀ (model_positive v) hp h r
    exact tendsto_nhds_unique (ht _) ((ht y).congr' (hs.mono fun i hi => (hi r a y).symm))
  have ht := canon_hasSum (model_positive v) x.val hd le_rfl hb
  exact ((v.U.operator g).hasSum ht).unique (ht.congr_fun fun r => fixed_layer v hu g r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
