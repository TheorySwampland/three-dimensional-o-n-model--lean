module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Record
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Both open half spaces see the same action on their common record.
The resulting complex isometry commutes with projection to the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Filter MeasureTheory Set QFTInfra.Foundation
open Recovery.Strong.Magnetic (Window info info_mono info_le record measurable_record)
open Recovery.Plane (space vacuum project planeSpace past future common halfSpace recordSpace)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped InnerProductSpace

open UniqueCFT.Entropy.Kosaki

namespace Change

variable {D U : Set (Point 2)} {Q : FieldLaw 2} (R : Change Q D)

/-- Apply the change of record to a function of one half space. -/
theorem pair_side (hU : U = future ∨ U = past) {x : Lp ℂ 2 Q.toMeasure}
    (hx : x ∈ lpMeas ℂ ℂ (info U) 2 Q.toMeasure) :
    ∃ y : Lp ℂ 2 Q.toMeasure, R.Pairs x y ∧ y ∈ lpMeas ℂ ℂ (info U) 2 Q.toMeasure := by
  obtain ⟨hD,hside⟩ := R.side U hU
  let j : Window U → Window D := fun f => ⟨f.val,f.property.1,f.property.2.trans hD⟩
  let take (w : Window D → ℝ) := w ∘ j
  have ht : Measurable take := Measurable.of_eval fun i => measurable_pi_apply (j i)
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  obtain ⟨f,hf,rfl⟩ := Measurable.exists_eq_measurable_comp (f := record U) hg.measurable
  have h : MemLp (f ∘ take) 2 (Q.toMeasure.map R.read) := by
    rw [← R.same]
    exact (memLp_map_measure_iff (hf.comp ht).aestronglyMeasurable
      (measurable_record D).aemeasurable).mpr ((Lp.memLp x).ae_eq hx)
  have hm := h.comp_of_map R.measurable_read.aemeasurable
  refine ⟨hm.toLp _,⟨f ∘ take,hf.comp ht,hx,hm.coeFn_toLp⟩,?_⟩
  have hr : Measurable[info U] (take ∘ R.read) := by
    let _ : MeasurableSpace (Field 2) := info U
    exact Measurable.of_eval fun i => Recovery.Strong.Magnetic.evaluate (R.test (j i)).property.1
      (hside (j i) i.property.2)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_,(hf.comp hr).stronglyMeasurable,hm.coeFn_toLp⟩

include R in
theorem plane_inter :
    lpMeas ℂ ℂ (info future) 2 Q.toMeasure ⊓ lpMeas ℂ ℂ (info past) 2 Q.toMeasure =
      planeSpace Q := by
  refine le_antisymm ?_ (le_inf (complex_lpMeas_le (R.shared.symm.le.trans inf_le_left))
    (complex_lpMeas_le (R.shared.symm.le.trans inf_le_right)))
  intro z hz
  have hr : realPart z ∈ recordSpace Q :=
    R.shared.le (show realPart z ∈ halfSpace Q future ⊓ halfSpace Q past from
      ⟨realPart_mem hz.1,realPart_mem hz.2⟩)
  have hi : imagPart z ∈ recordSpace Q :=
    R.shared.le (show imagPart z ∈ halfSpace Q future ⊓ halfSpace Q past from
      ⟨imagPart_mem hz.1,imagPart_mem hz.2⟩)
  rw [← complexVector_parts z]
  exact Submodule.add_mem _ (complexVector_mem hr) (Submodule.smul_mem _ _ (complexVector_mem hi))

theorem pair_plane (x : space Q) : ∃ y : space Q, R.Pairs x.val y.val := by
  have hx := R.plane_inter.symm.le x.property
  obtain ⟨u,hu,hu'⟩ := R.pair_side (.inl rfl) hx.1
  obtain ⟨v,hv,hv'⟩ := R.pair_side (.inr rfl) hx.2
  have he : u = v := Lp.ext (hu.unique hv)
  subst v
  exact ⟨⟨u,R.plane_inter.le ⟨hu',hv'⟩⟩,hu⟩

/-- The induced motion on the plane. -/
def act : space Q ≃ₗᵢ[ℂ] space Q :=
  let f := fun x => (R.pair_plane x).choose
  have hf (x) : R.Pairs x.val (f x).val := (R.pair_plane x).choose_spec
  have hi : Function.Involutive f :=
    fun x => Subtype.ext (Lp.ext ((hf (f x)).unique (hf x).symm))
  have ha (x y : space Q) : f (x+y) = f x + f y := by
    refine Subtype.ext (Lp.ext ((hf (x+y)).unique ?_))
    exact ((hf x).combine (hf y) (f := (· + ·)) (continuous_fst.add continuous_snd).measurable).congr
      (Lp.coeFn_add x.val y.val).symm (Lp.coeFn_add (f x).val (f y).val).symm
  have hs (a : ℂ) (x : space Q) : f (a • x) = a • f x := by
    refine Subtype.ext (Lp.ext ((hf (a • x)).unique ?_))
    exact ((hf x).comp (f := fun z => a • z) (continuous_id.const_smul a).measurable).congr
      (Lp.coeFn_smul a x.val).symm (Lp.coeFn_smul a (f x).val).symm
  have hn (x : space Q) : ‖f x‖ = ‖x‖ := by
    have h := (hf x).inner (hf x)
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact Complex.ofReal_injective (by push_cast; exact h.symm)
  { toFun := f
    invFun := f
    left_inv := hi
    right_inv := hi
    map_add' := ha
    map_smul' := hs
    norm_map' := hn }

theorem pairs_act (x : space Q) : R.Pairs x.val (R.act x).val := (R.pair_plane x).choose_spec

theorem act_twice (x : space Q) : R.act (R.act x) = x :=
  Subtype.ext (Lp.ext ((R.pairs_act _).unique (R.pairs_act x).symm))

theorem act_vacuum : R.act (vacuum Q) = vacuum Q :=
  Subtype.ext (Lp.ext ((R.pairs_act _).unique ⟨fun _ => 1,measurable_const,
    Recovery.Plane.vacuum_ae Q,Recovery.Plane.vacuum_ae Q⟩))

theorem Pairs.project {R : Change Q D} {x y : Lp ℂ 2 Q.toMeasure} (h : R.Pairs x y) :
    R.act (project Q x) = project Q y := by
  refine ext_inner_left ℂ fun v => ?_
  obtain ⟨u,rfl⟩ := R.act.surjective v
  have hp (v : space Q) (w : Lp ℂ 2 Q.toMeasure) : ⟪v,Recovery.Plane.project Q w⟫_ℂ = ⟪v.val,w⟫_ℂ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v w
  rw [R.act.inner_map_map,hp,hp]
  exact (R.pairs_act u).inner h

end Change
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
