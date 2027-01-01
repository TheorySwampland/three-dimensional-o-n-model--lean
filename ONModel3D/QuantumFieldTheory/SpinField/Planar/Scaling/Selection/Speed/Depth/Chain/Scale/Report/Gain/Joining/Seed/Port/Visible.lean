module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Coordinate

/-! The short record fixes every available initial letter and every
pre-read tile at one of these letters. The unobserved coordinates
of the private rows need never be exposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)

variable {A U : Type} [Nonempty A] {m R L : ℕ} {v : Site}
    {Γ : Finset Site} {D : Layout m}


open Stress.Fixed.Construction.Mesh.Root
variable {n t : ℕ} {i : Site} {T : Finset Site}

open Shield.Layer (Pixel)
open Shield.Lattice
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
variable {r w : ℕ} {p : Pixel D} {x y : Site} {σ : Shield.Layer.Sensor D}

theorem add : (brief (A := A) (U := U) D v R L t i (T ∩ Trace.window t i)).Adds
    (broad D v R L T) := by
  constructor
  · intro j hj
    rw [brief,pin] at hj
    rw [broad,pin]
    refine ⟨hj.1,mem_sdiff.mpr ⟨hj.1,?_⟩⟩
    have he := mem_sdiff.mp (Block.mem_region.mp hj.2)
    exact fun h => he.2 (mem_inter.mpr ⟨Block.mem_region.mp h,he.1⟩)
  intro x y h j _
  exact congrArg (fun a => Carrier.extend a j)
    (show letters D v R x = letters D v R y from h)

theorem label (h : slot D v p ∈ box (combine R m)) (a : D.State A U) :
    Carrier.extend (letters D v R a) (slot D v p) = a (.inl p) := by
  rw [letters,Reading.read_flat _ _ _ h,slot,add_sub_cancel,Layout.slot,Reading.unpack_child]
  rw [D.input_eq a p.1.property]

theorem visible (g : Scene D L 0 w r (origin m v i) σ)
    (hw : w ≤ t) (ht : Trace.window t i ⊆ box (combine R m)) :
    Single.Visible g (broad (A := A) (U := U) D v R L T)
      (brief D v R L t i (T ∩ Trace.window t i)) := by
  have slot_in (p : Pixel D) (h : allowed D L 0 w r (origin m v i) (.inl p)) :
      slot D v p ∈ Trace.window t i :=
    mem_move_box.mpr ((mem_move_box.mp (within h)).trans (Nat.cast_le.mpr hw))
  refine ⟨add,?_,?_⟩
  · intro p h a b hab
    have hs := slot_in p h
    rw [← label (ht hs) a,← label (ht hs) b]
    exact hab _ hs
  intro p h hp y hy
  obtain ⟨x,hx,hx'⟩ := hp
  rw [broad,pin] at hx'
  rw [brief,pin]
  have he := mem_sdiff.mp hx'.2
  constructor
  · change _ ∈ region 0 L _
    rw [Block.mem_region,located g h hy,← located g h hx]
    exact Block.mem_region.mp he.1
  change _ ∈ region 0 L _
  rw [Block.mem_region,located g h hy]
  exact mem_sdiff.mpr ⟨slot_in p h,fun h' => he.2 (Block.mem_region.mpr
    ((located g h hx).symm ▸ (mem_inter.mp h').1))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
