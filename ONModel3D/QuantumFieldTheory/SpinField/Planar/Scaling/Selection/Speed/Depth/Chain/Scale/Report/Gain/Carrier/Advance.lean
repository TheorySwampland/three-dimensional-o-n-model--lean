module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Flux

/-! The block-summed moving posterior preserves the space of translation differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Reference Meet.Reading Meet.Reading.Orbit Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open Meet.Restart.Layer (translate turn)
open scoped Classical

variable {A : Type} [MeasurableSpace A] {p q : Letters A}

/-- Sum the fine translations inside one block before taking the posterior. -/
def blockSum (hq : Homogeneous q) (m : ℕ) : Hilbert q →L[ℝ] Hilbert q :=
  ∑ d : ↥(box m), translate hq d.val

theorem blockSum_apply (hq : Homogeneous q) (m : ℕ) (f : Hilbert q) :
    blockSum hq m f = ∑ d : ↥(box m), translate hq d.val f := by
  rw [blockSum, _root_.sum_apply]

/-- The span of translation differences in the entire letter Hilbert space. -/
def shiftSpan (hq : Homogeneous q) : Submodule ℝ (Hilbert q) :=
  Submodule.span ℝ {g | ∃ u : Site, ∃ f : Hilbert q, g = translate hq u f - f}

theorem flux_mem (hq : Homogeneous q) (u : Site) (f : Hilbert q) :
    translate hq u f - f ∈ shiftSpan hq :=
  Submodule.subset_span ⟨u, f, rfl⟩

theorem translate_apply_add (hq : Homogeneous q) (u v : Site) (f : Hilbert q) :
    translate hq (u + v) f = translate hq u (translate hq v f) := by
  rw [Meet.Restart.Layer.translate_add, ContinuousLinearMap.comp_apply]

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {K : Channel (width m) A}

/-- The genuine posterior of the block sum between two adjacent laws. -/
def advance (hq : Homogeneous q) (hpos : ∀ V x, 0 < entries q V x)
    (hk : K.push q = p) : Hilbert q →L[ℝ] Hilbert p :=
  (Reverse.posterior (Hilbert.sample q hpos) hk).comp (blockSum hq m)

theorem advance_apply (hq : Homogeneous q) (hpos : ∀ V x, 0 < entries q V x)
    (hk : K.push q = p) (f : Hilbert q) :
    advance hq hpos hk f = Reverse.posterior (Hilbert.sample q hpos) hk (blockSum hq m f) := rfl

theorem advance_shift_sub (hp : Homogeneous p) (hq : Homogeneous q)
    (hpos : ∀ V x, 0 < entries q V x) (hk : K.push q = p) (v : Site) (f : Hilbert q) :
    advance hq hpos hk (translate hq v f - f) =
      ∑ d : ↥(box m),
        let g := Reverse.posterior (Hilbert.sample q hpos) hk (translate hq (turn m v d).val f)
        translate hp (index 0 m (d.val + v)) g - g := by
  let R := Reverse.posterior (Hilbert.sample q hpos) hk
  let X (d : ↥(box m)) := R (translate hq d.val f)
  have he (d : ↥(box m)) :
      R (translate hq d.val (translate hq v f)) =
        translate hp (index 0 m (d.val + v)) (X (turn m v d)) := by
    unfold X R
    rw [← translate_apply_add, ← translate_step hp hq hpos hk, ← translate_apply_add]
    have hi : width m • index 0 m (d.val + v) + (turn m v d).val = d.val + v :=
      add_sub_cancel _ _
    rw [hi]
  rw [map_sub, advance_apply, advance_apply, blockSum_apply, blockSum_apply, map_sum, map_sum]
  change (∑ d : ↥(box m), R (translate hq d.val (translate hq v f))) - (∑ d, X d) = _
  rw [← Equiv.sum_comp (turn m v) X, ← sum_sub_distrib]
  exact sum_congr rfl fun d _ => congrArg (· - X (turn m v d)) (he d)

theorem advance_flux (hp : Homogeneous p) (hq : Homogeneous q)
    (hpos : ∀ V x, 0 < entries q V x) (hk : K.push q = p)
    {f : Hilbert q} (hf : f ∈ shiftSpan hq) : advance hq hpos hk f ∈ shiftSpan hp := by
  suffices shiftSpan hq ≤ Submodule.comap (advance hq hpos hk).toLinearMap (shiftSpan hp) from this hf
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, g, rfl⟩
  change advance hq hpos hk (translate hq v g - g) ∈ shiftSpan hp
  rw [advance_shift_sub hp]
  exact (shiftSpan hp).sum_mem fun _ _ => flux_mem hp _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
