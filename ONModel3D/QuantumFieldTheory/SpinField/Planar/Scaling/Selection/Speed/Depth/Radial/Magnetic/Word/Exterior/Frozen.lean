module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AtLetterProduct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Excise

/-! Freezing one letter of a moving table does not enlarge its
support. In the conditional expansion only the single-letter law
has an infinite spatial tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (e : Estimates hk) (L : Module.Dual ℝ (regular hk)) (S : Finset Site)

variable (i : Site) (x : ↥({i} : Finset Site) → A)

def conditional := eliminate e i (flag {i} x ⟨_,regular_one e⟩)

theorem decompose (f : regular hk) :
    eliminate e i f = ∑ z, times (conditional e i z) (atLetter e i z f) := by
  simp only [conditional,atLetter_condition,← map_sum]
  exact congrArg (eliminate e i) ((label (hk := hk)).total {i} f).symm

variable {S}

theorem frozen_support {f : regular hk} (hf : Supported S f) :
    Supported S (atLetter e i x f) := by
  rw [Supported,Sample.localize_apply,Sample.projection] at hf
  let a := fun y => (source hk).average S y f.val
  obtain ⟨g,hg⟩ := Meet.Restart.Layer.freeze q S x a
  have he : atLetter e i x f = cylinder hk g := by
    have h₁ : flag {i} x f = flag {i} x (cylinder hk g) := by
      apply Subtype.ext
      change cut {i} x f.val = cut {i} x ((Hilbert.tests q).expand (S.erase i) g)
      exact (congrArg (cut {i} x) (show (Hilbert.tests q).expand S a = f.val from hf).symm).trans hg.symm
    exact (atLetter_mask e i x _ _ h₁).trans
      (atLetter_fixed e i x (Subtype.ext (condition_expand (notMem_erase i S) g)))
  rw [he]
  exact (source hk).localize_expand (erase_subset i S) g

theorem frozen_moderate {f : ℕ → regular hk} (hf : Moderate f) :
    Moderate (fun n => atLetter e i x (f n)) := by
  let z := flag {i} x (reverse e (undoLetter e i x))
  have he (n) : atLetter e i x (f n) = eliminate e i (times z (f n)) := by
    rw [atLetter_apply]
    dsimp only [z]
    rw [mask_times]
  have hm := (Insertion.Moderate.const z).product hf
  intro p hp
  obtain ⟨d,C,hC,h⟩ := hm p hp
  refine ⟨d,C,hC,?_⟩
  filter_upwards [h] with n hn
  rw [he]
  refine le_trans ?_ hn
  change moment p (eliminate e i (times z (f n))) ≤ moment p (times z (f n))
  rw [moment,moment,← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono (regular_moment _ p).eLpNorm_ne_top
    (condition_moment (hk := hk) i _ p (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
