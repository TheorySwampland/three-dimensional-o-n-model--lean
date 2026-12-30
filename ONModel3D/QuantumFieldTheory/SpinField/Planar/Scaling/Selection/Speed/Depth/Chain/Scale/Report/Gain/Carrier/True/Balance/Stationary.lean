module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Word.Moment

/-! Homogeneous word laws restrict correctly after a shift of the
observation window. A block shift is a full-width shift of the fine word. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (child grid)
open Meet.Restart.Layer (shift_preserves)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {W : Finset Site} {z : Site} {p : Letters A} {n N : ℕ}

theorem table_integral (p : Letters A) (hp : ∀ S x, 0 < entries p S x)
    (f : (↥V → A) → ℝ) :
    (table p hp V).mean f = ∫ w, f (V.restrict w) ∂p.toMeasure := by
  let t := V.restrict (π := fun _ => A)
  have ht : Measurable t := Finset.measurable_restrict V
  have hf : Integrable f (p.toMeasure.map t) := Integrable.of_finite
  rw [← integral_map ht.aemeasurable hf.aestronglyMeasurable,integral_fintype hf]
  refine sum_congr rfl fun x _ => ?_
  rw [map_measureReal_apply ht (measurableSet_singleton _)]
  rfl

theorem table_crop (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p) (h : move z W ⊆ V) :
    Image (table p hp V) (table p hp W) (crop h) := by
  refine Image.of_mean fun f => ?_
  rw [table_integral,table_integral]
  have hf : Measurable (fun w : Site → A => f (W.restrict w)) :=
    (measurable_of_finite f).comp (Finset.measurable_restrict _)
  have ht := shift_preserves hh z
  exact (integral_map ht.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ w, f (W.restrict w) ∂μ) ht.map_eq)

theorem block_place (h : move z (box n) ⊆ box N) (m : ℕ) :
    move (width m • z) (box (combine n m)) ⊆ box (combine N m) := by
  intro j hj
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
  obtain ⟨⟨u,d⟩,he⟩ := (grid n m).surjective ⟨a,ha⟩
  have hu : child m u.val d = a := congrArg Subtype.val he
  have hv : child m (z+u.val) d ∈ box (combine N m) := (grid N m (atSite h u,d)).property
  change width m • z + a ∈ _
  rw [← hu]
  simpa only [child,smul_add,add_assoc] using hv

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem crop_group (h : move z (box n) ⊆ box N) (m : ℕ) (x : Word A (combine N m)) :
    crop h (group A N m x) = group A n m (crop (block_place h m) x) := by
  funext i d
  refine congrArg x (Subtype.ext ?_)
  change child m (z+i.val) d = width m • z + child m i.val d
  rw [child,child,smul_add,add_assoc]

theorem block_crop (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)
    (h : move z (box n) ⊆ box N) (m : ℕ) :
    Image (blockTable p hp m N) (blockTable p hp m n) (crop h) := by
  have he : Image (blockTable p hp m N) (table p hp (box (combine N m))) (group A N m).symm :=
    image_equiv _ fun _ => rfl
  have hi := (he.comp (table_crop hp hh (block_place h m))).comp (block_image p hp m n)
  have ht : (group A n m) ∘ (crop (block_place h m) ∘ (group A N m).symm) = crop h := by
    funext x
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      (crop_group h m ((group A N m).symm x)).symm
  rwa [ht] at hi

theorem history_crop (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)
    (h : move z (box n) ⊆ box N) {m : ℕ} (J : Word A m → Law F) :
    Image (tape (blockTable p hp m N) J) (tape (blockTable p hp m n) J) (crop h) :=
  (block_crop hp hh h m).tape_crop J

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
