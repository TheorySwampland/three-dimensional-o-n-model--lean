module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Equivariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Sensor

/-! A translated potential layer is an actual finite cylinder.
Its moments are those of the original word under the homogeneous law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory Reference Meet.Reading StatisticalMechanics
open Recovery.Letter (Word)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A}

def atom (h : Homogeneous p) (layers : ∀ r, Word A r → ℝ) (r : ℕ) (u : Site) : Hilbert p :=
  Layer.translate h u ((Hilbert.tests p).expand (box r) (layers r))

theorem atom_ae (h : Homogeneous p) (layers : ∀ r, Word A r → ℝ) (r : ℕ) (u : Site) :
    ⇑(atom h layers r u) =ᵐ[p.toMeasure]
      fun w => layers r ((box r).restrict (Reference.shift u w)) :=
  (Layer.translate_ae h u _).trans
    ((Layer.shift_preserves h u).quasiMeasurePreserving.ae_eq_comp
      (Meet.Terminal.evaluate_word p (box r) (layers r)))

theorem translated_box_mem {u i : Site} {m r : ℕ} (hu : u ∈ box m) (hi : i ∈ move u (box r)) :
    i ∈ box (m + r) := by
  rw [Critical.mem_box_norm, Nat.cast_add]
  have hs := norm_add_le (i - u) u
  rw [sub_add_cancel] at hs
  exact (hs.trans (add_le_add ((mem_move_box ..).mp hi)
    (Critical.mem_box_norm.mp hu))).trans_eq (add_comm _ _)

theorem atom_difference (h : Homogeneous p) (layers : ∀ r, Word A r → ℝ)
    {m r : ℕ} {i u : Site} (hi : i ∈ box m) (hu : u ∉ box (m + r)) :
    Layer.difference p i (atom h layers r u) = 0 := by
  have hit : i ∉ move u (box r) := by
    intro hui
    apply hu
    apply translated_box_mem hi
    rwa [mem_move_box, norm_sub_rev, ← mem_move_box]
  rw [atom, Layer.translate_expand]
  let a (x : ↥(move u (box r)) → A) := layers r (x ∘ moveIndex u (box r))
  let f := (Hilbert.tests p).expand (move u (box r)) a
  change f - LocalTest.condition p i f = 0
  exact sub_eq_zero.mpr (LocalTest.condition_expand hit a).symm

theorem atom_memLp (h : Homogeneous p) (layers : ∀ r, Word A r → ℝ) (r : ℕ) (u : Site) (k : ℕ) :
    MemLp (atom h layers r u) k p.toMeasure := by
  refine MemLp.of_bound (Lp.memLp _).aestronglyMeasurable (∑ x, ‖layers r x‖) ?_
  filter_upwards [atom_ae h layers r u] with w hw
  rw [hw]
  exact Finset.single_le_sum (f := fun y => ‖layers r y‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _)

theorem atom_integral (h : Homogeneous p) (layers : ∀ r, Word A r → ℝ) (r : ℕ) (u : Site)
    (F : ℝ → ℝ) :
    Integrable (fun w => F (atom h layers r u w)) p.toMeasure ∧
      (∫ w, F (atom h layers r u w) ∂p.toMeasure) =
        ∑ x, entries p (box r) x * F (layers r x) := by
  let t : (Site → A) → Word A r := (box r).restrict ∘ Reference.shift u
  let f : Word A r → ℝ := F ∘ layers r
  have ht : Measurable t := (Finset.measurable_restrict _).comp (measurable_shift _)
  have he : (fun w => F (atom h layers r u w)) =ᵐ[p.toMeasure] f ∘ t := by
    filter_upwards [atom_ae h layers r u] with w hw
    exact congrArg F hw
  have hm : p.toMeasure.map t = p.toMeasure.map ((box r).restrict (π := fun _ => A)) := by
    unfold t
    rw [← Measure.map_map (Finset.measurable_restrict _) (measurable_shift _),
      (Layer.shift_preserves h u).map_eq]
  have hfin : Integrable f (p.toMeasure.map t) := Integrable.of_finite
  refine ⟨(hfin.comp_measurable ht).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  change (∫ w, f (t w) ∂p.toMeasure) = _
  rw [← integral_map ht.aemeasurable hfin.aestronglyMeasurable, integral_fintype hfin]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hm, map_measureReal_apply (Finset.measurable_restrict _) (measurableSet_singleton _)]
  rfl

theorem atom_moment (h : Homogeneous p) (layers : ∀ r, Word A r → ℝ) (r : ℕ) (u : Site) (k : ℕ) :
    Integrable (fun w => |atom h layers r u w| ^ k) p.toMeasure ∧
      (∫ w, |atom h layers r u w| ^ k ∂p.toMeasure) =
        ∑ x, entries p (box r) x * |layers r x| ^ k :=
  atom_integral h layers r u (fun a => |a| ^ k)

theorem atom_zmoment (h : Homogeneous p) (layers : ∀ r, Word A r → ℝ) (r : ℕ) (u : Site) (k : ℤ) :
    Integrable (fun w => |atom h layers r u w| ^ k) p.toMeasure ∧
      (∫ w, |atom h layers r u w| ^ k ∂p.toMeasure) =
        ∑ x, entries p (box r) x * |layers r x| ^ k :=
  atom_integral h layers r u (fun a => |a| ^ k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
