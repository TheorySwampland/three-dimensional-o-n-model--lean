module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Retain

/-! A complete coarse subrecord can be fixed before averaging the remaining independent reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

open Magnetic.Word.Survey.History (embed support_mono)

theorem parent (hc : Meet.Mixing.Interior K) (v : Site) (z : ↥K.cell) :
    Block.index 0 m (width m • v + z.val) = v := by
  apply Block.mem_tile.mp
  rw [Block.tile,Block.center,zero_add,StatisticalMechanics.mem_move]
  exact (Meet.Terminal.cell hc z).property

theorem inside (hc : Meet.Mixing.Interior K) {v : Site} (hv : v ∈ K.support S) :
    Block.index 0 m v ∈ S := by
  obtain ⟨u,hu,hv⟩ := mem_biUnion.mp hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  rwa [parent hc u ⟨z,hz⟩]

theorem image (hc : Meet.Mixing.Interior K) (he : K.cell.Nonempty)
    (hs : K.support S ⊆ T) : S ⊆ T.image (Block.index 0 m) := by
  obtain ⟨z,hz⟩ := he
  exact fun v hv => mem_image.mpr ⟨_,hs (K.address (⟨v,hv⟩ : ↥S) ⟨z,hz⟩).property,
    parent hc v ⟨z,hz⟩⟩

def overwrite (z : ↥S → A) (b : ↥T → A) (v : ↥S) :=
  if hv : v.val ∈ T then b ⟨v.val,hv⟩ else z v

omit [Fintype A] in
theorem overwrite_old (h : T ⊆ S) (z : ↥S → A) : overwrite z (project h z) = z := by
  funext v
  unfold overwrite
  split <;> rfl

omit [Fintype A] in
theorem overwrite_new (h : T ⊆ S) (z : ↥S → A) (b : ↥T → A) :
    project h (overwrite z b) = b :=
  funext fun v => dite_eq_left v.property

omit [Fintype A] in
theorem overwrite_congr {x y : ↥S → A} (b : ↥T → A)
    (he : ∀ v : ↥S, v.val ∉ T → x v = y v) :
    overwrite x b = overwrite y b := by
  funext v
  unfold overwrite
  split
  · rfl
  exact he _ (by assumption)

variable [Nonempty A]

theorem marginal (h : T ⊆ S) (hs : K.support S ⊆ V) (x : ↥V → A)
    (f : (↥T → A) → ℝ) :
    (K.block S (project hs x)).mean (fun z => f (project h z)) =
      (K.block T (project ((support_mono K h).trans hs) x)).mean f :=
  Letter.Packet.Field.Overlap.marginal
    (fun i : ↥S => K.rule (project hs x ∘ K.address i)) (embed h) f

theorem split_block (h : T ⊆ S) (hs : K.support S ⊆ V) (x : ↥V → A)
    (b : ↥T → A) (f : (↥S → A) → ℝ) :
    (K.block T (project ((support_mono K h).trans hs) x)).mass b *
      (K.block S (project hs x)).mean (fun z => f (overwrite z b)) =
    (K.block S (project hs x)).mean (fun z => if project h z = b then f z else 0) := by
  let u := fun z : ↥S → A => f (overwrite z b)
  let v := fun y : ↥T → A => if y = b then 1 else (0:ℝ)
  have h₁ : (K.block T (project ((support_mono K h).trans hs) x)).mean v =
      (K.block T (project ((support_mono K h).trans hs) x)).mass b := by
    simp only [Law.mean,v,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  have h₂ : ∀ x y : ↥S → A, (∀ i ∉ Set.range (embed h), x i = y i) → u x = u y := by
    intro x y he
    exact congrArg f (overwrite_congr b fun i hi => he i (by
      rintro ⟨w,rfl⟩
      exact hi w.property))
  rw [← h₁,mul_comm]
  refine (Letter.Packet.Field.Overlap.factor
    (fun i : ↥S => K.rule (project hs x ∘ K.address i)) (embed h) u v h₂).symm.trans ?_
  apply congrArg (K.block S (project hs x)).mean
  funext z
  change f (overwrite z b) * (if project h z = b then 1 else 0) = _
  by_cases he : project h z = b
  · rw [ite_eq_left he,ite_eq_left he,mul_one,← he,overwrite_old]
  rw [ite_eq_right he,ite_eq_right he,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
