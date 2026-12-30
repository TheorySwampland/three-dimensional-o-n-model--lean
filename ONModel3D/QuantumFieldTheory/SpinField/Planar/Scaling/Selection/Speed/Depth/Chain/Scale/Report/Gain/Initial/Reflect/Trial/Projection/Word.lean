module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross

/-! Read the partial potential at an arbitrary translate in the
outer word. Its expansion in the letter Hilbert space is a translate
of the corresponding central projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries Homogeneous)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate translate_expand)
open Meet.Correction (expand expand_apply)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Nonempty A] {R a b : ℕ} {i : Site}

/-- The potential at one anchor of the summation box. -/
def fieldAt (f : ∀ k, Word A k → ℝ) (a : ℕ) (i : Site) (x : Word A R) : ℝ :=
  partialField f a (Reference.shift i (Carrier.extend x))

theorem fieldAt_local (f : ∀ k, Word A k → ℝ) (ha : a ≤ b)
    {x z : Word A R} (hx : ∀ j ∈ StatisticalMechanics.move i (box b),
      Carrier.extend x j = Carrier.extend z j) :
    fieldAt f a i x = fieldAt f a i z := by
  unfold fieldAt partialField
  refine sum_congr rfl fun k hk => congrArg (f k) (funext fun j => ?_)
  exact hx _ ((mem_move i j.val).mpr (Critical.Cut.box_subset
    ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans ha) j.property))

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Reference.Letters A}

theorem fieldAt_expand (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x) (V : Hilbert p)
    (hw : StatisticalMechanics.move i (box a) ⊆ box R) :
    (Hilbert.tests p).expand (box R) (fieldAt (canon hp V) a i) =
      translate hh i ((Hilbert.sample p hp).localize (box a) V) := by
  let f (k : ℕ) (x : Word A R) := canon hp V k (slice i k x)
  have he : fieldAt (R := R) (canon hp V) a i = ∑ k ∈ range (a+1), f k := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [← expand_apply,he,map_sum,← canon_sum,map_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := (window_mono i (Nat.lt_succ_iff.mp (mem_range.mp hk))).trans hw
  rw [expand_apply,translate_expand,Meet.Reading.Tests.expand_refine (Hilbert.tests p) hk']
  exact congrArg _ (funext fun x => congrArg (canon hp V k) (slice_energy_word hk' x))

omit [Nonempty A] in
theorem absolute_expand (hp : ∀ S x, 0 < entries p S x) (F G : Word A R → ℝ) :
    (∑ x, entries p (box R) x * |F x - G x|) ≤
      ‖(Hilbert.tests p).expand (box R) F - (Hilbert.tests p).expand (box R) G‖ := by
  rw [← expand_apply,← expand_apply,← map_sub,expand_apply,← Meet.Fisher.expand_second hp]
  exact Real.le_sqrt_of_sq_le (Meet.Erase.jensen (Meet.Taylor.table p hp (box R)) (F-G))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
