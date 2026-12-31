module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Advance
import Mathlib.Tactic.Positivity

/-! Forward identification through finite columns. At the arrival
time only the total field, not the residual, needs a uniform budget. -/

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

open Chain.Scale.Report.Gain.Carrier (advance blockSum blockSum_apply)
open Chain.Scale.Report.Gain.Carrier.Contact (follows_word)
open Chain.Scale.Report.Gain.Carrier.Spin.Signal (advance_word follows_of_box)

variable {p' : I → Letters A} {V : ∀ i, Hilbert (p i)} {Z W : ∀ i, Hilbert (p' i)}
    {u z : Hilbert v.q} {err : I → ℝ}

set_option maxHeartbeats 600000 in
theorem arrival [l.NeBot] (h : Base l p v.q) (h' : Base l p' v.q)
    (hh : ∀ i, Homogeneous (p i))
    (hd : 0 < d) (hb : ∀ᶠ i in l, Decays (p' i) 2 d C (canon (h'.positive i) (W i)))
    (hv : Follows l p v.q V u) (hz : Follows l p' v.q Z z)
    (he : Tendsto err l (𝓝 0)) (hw : ∀ᶠ i in l, ∃ hi : v.K.push (p i) = p' i,
      ‖W i - (advance (hh i) (h.positive i) hi (V i) + Z i)‖ ≤ err i) :
    Follows l p' v.q W (advance v.homogeneous (model_positive v) v.fixed u + z) := by
  have hbs : Follows l p v.q (fun i => blockSum (hh i) m (V i)) (blockSum v.homogeneous m u) := by
    simp only [blockSum_apply]
    exact Follows.sum _ fun x _ => hv.translate hh v.homogeneous x.val
  refine follows_of_box h'.tendsto h'.positive h'.limit (k := 1) le_rfl hd hb fun n x => ?_
  let S := box n
  let e i := (Hilbert.tests (p' i)).word S x
  let f i := (∑ y : ↥(v.K.support S) → A, ⟪(Hilbert.tests (p i)).word (v.K.support S) y,
      blockSum (hh i) m (V i)⟫ * (v.K.block S y).mass x) + ⟪e i,Z i⟫
  have hf : Tendsto f l
      (𝓝 ⟪(Hilbert.tests v.q).word S x,advance v.homogeneous (model_positive v) v.fixed u + z⟫) := by
    rw [inner_add_right,advance_word]
    exact (tendsto_finsetSum univ fun y _ =>
      ((follows_word _ y).inner h.tendsto hbs).mul_const _).add
        ((follows_word S x).inner h'.tendsto hz)
  have he' := ((follows_word S x).norm h'.tendsto).mul he
  rw [mul_zero] at he'
  have hdiff : Tendsto (fun i => ⟪e i,W i⟫ - f i) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he')
    filter_upwards [hw] with i hi
    obtain ⟨ht,h₁⟩ := hi
    have h₂ : f i = ⟪e i,advance (hh i) (h.positive i) ht (V i) + Z i⟫ := by
      rw [inner_add_right]
      unfold e
      rw [advance_word]
    rw [h₂,← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
  simpa only [zero_add,sub_add_cancel] using hdiff.add hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
