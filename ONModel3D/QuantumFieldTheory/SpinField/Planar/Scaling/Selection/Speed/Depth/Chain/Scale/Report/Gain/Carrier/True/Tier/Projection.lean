module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Operator
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

/-! The moving posterior commutes with the cube action on the two
different laws. In particular, averaging commutes with the block sum
followed by this posterior. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter MeasureTheory Reference
open Meet.Restart
open Meet.Reading (Hilbert event)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {p q : Letters A} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    (h : Symmetric β p) (hK : Respects β K)

theorem Symmetric.rotate_summed {k : ℕ} {d D : ℝ} {f : ∀ r, Word A r → ℝ}
    (a : Group3) (hk : 1 ≤ k) (hd : 0 < d) (hf : Decays p (2*k) d D f) :
    (h.action hK).operator a⁻¹ (summed p f) = summed p (rotate β a f) := by
  have ht := ((h.action hK).operator a⁻¹).hasSum (Transport.summed_hasSum hd hk hf)
  exact ((ht.congr_fun fun r => (h.expand hK a f r).symm).tsum_eq).symm

theorem Symmetric.project_summed {k : ℕ} {d D : ℝ} {f : ∀ r, Word A r → ℝ}
    (hp : ∀ V x, 0 < entries p V x) (hk : 1 ≤ k) (hd : 0 < d) (hf : Decays p (2*k) d D f) :
    h.projection hK (summed p f) = summed p (average β f) := by
  rw [h.project,average,summed_scale,summed_sum (fun a _ => h.rotate_decays hp a (by omega) hf) hd hk]
  simp only [h.rotate_summed hK _ hk hd hf]

variable [Nonempty A] (h' : Symmetric β q)

theorem Symmetric.posterior (hp : ∀ V x, 0 < entries p V x) (hs : K.push p = q)
    (a : Group3) (f : Hilbert p) :
    (h'.action hK).operator a (Meet.Reading.Reverse.posterior (Hilbert.sample p hp) hs f) =
      Meet.Reading.Reverse.posterior (Hilbert.sample p hp) hs ((h.action hK).operator a f) := by
  let U := h.action hK
  let V := h'.action hK
  let F := Meet.Reading.Reverse.posterior (Hilbert.sample p hp) hs
  let X := V.operator a (F f)
  let Y := F (U.operator a f)
  have hx := (Lp.memLp X).integrable (by norm_num)
  have hy := (Lp.memLp Y).integrable (by norm_num)
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _ hx hy fun S hS _ => ?_)
  refine Recovery.Layer.Band.Tree.alignment measurable_id measurable_id hx hy (.of_forall fun n v => ?_) S hS
  change (∫ x in event (box n) v, X x ∂q.toMeasure) = ∫ x in event (box n) v, Y x ∂q.toMeasure
  unfold X Y F
  rw [V.integral_event,integral_column hp hs,integral_column hp hs]
  let W := box n
  let Z (x : Site → A) := f x * (K.block W ((K.support W).restrict x)).mass (V.pattern a n v)
  have hz : AEStronglyMeasurable Z p.toMeasure := by
    have hm := (measurable_of_finite (fun w => (K.block W w).mass (V.pattern a n v))).comp
      (Finset.measurable_restrict (X := fun _ : Site => A) (K.support W))
    exact (Lp.memLp f).aestronglyMeasurable.mul hm.aestronglyMeasurable
  have hu := U.preserves a
  have hz' : AEStronglyMeasurable Z (p.toMeasure.map (U.act a)) := hu.map_eq.symm ▸ hz
  refine Eq.trans (b := ∫ x, Z (U.act a x) ∂p.toMeasure) ?_ (integral_congr_ae ?_)
  · rw [← integral_map hu.measurable.aemeasurable hz',hu.map_eq]
  filter_upwards [U.operator_ae a f] with x he
  exact congrArg₂ (· * ·) he.symm (U.columns a n v x)

theorem Symmetric.project_advance (hh : Homogeneous p) (hp : ∀ V x, 0 < entries p V x) (hs : K.push p = q)
    (f : Hilbert p) :
    h'.projection hK (advance hh hp hs f) = advance hh hp hs (h.projection hK f) := by
  rw [h'.project,h.project,map_smul,map_sum]
  refine congrArg (fun v : Hilbert q => (Fintype.card Group3:ℝ)⁻¹ • v) (sum_congr rfl fun a _ => ?_)
  rw [advance_apply,advance_apply,h.posterior hK h']
  refine congrArg (Meet.Reading.Reverse.posterior (Hilbert.sample p hp) hs) ?_
  let U := h.action hK
  rw [blockSum_apply,blockSum_apply,map_sum]
  exact Fintype.sum_equiv (U.index a⁻¹ m) _ _ fun u => U.operator_shift hh a⁻¹ u.val f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
