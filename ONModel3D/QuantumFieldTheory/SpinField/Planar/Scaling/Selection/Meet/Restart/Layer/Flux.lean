module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Translate.Step
import Mathlib.Tactic.Abel

/-! Regroup translated fine cells by their residue in the odd
block. The resulting integral multiples of the block width are
coarse translations after one reverse step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)
    (hh : Homogeneous q)

open StatisticalMechanics LocalTest
open Reading.Orbit renaming weight → stageWeight
open Recovery.Layer.Band.Tree (child child_mem)
open Recovery.Layer.Band.Tree renaming offset → displacement
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)

def flux : Submodule ℝ (regular hk) :=
  Submodule.span ℝ {g | ∃ u h, g = shiftMap hk hh u h - h}

theorem flux_mem (u : Site) (h : regular hk) :
    shiftMap hk hh u h - h ∈ flux hk hh :=
  Submodule.subset_span ⟨u,h,rfl⟩

theorem flux_le {M : Type*} [AddCommGroup M] [Module ℝ M] (F : regular hk →ₗ[ℝ] M)
    (hf : ∀ u h, F (shiftMap hk hh u h) = F h) :
    flux hk hh ≤ LinearMap.ker F := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u,h,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,hf,sub_self]

theorem flux_average : flux hk hh ≤ LinearMap.ker (average hk) :=
  flux_le hk hh _ (shift_mean hk hh)

theorem flux_gradient (e : Estimates hk) (i : Site) :
    flux hk hh ≤ LinearMap.ker (gradient hh e i) :=
  flux_le hk hh _ (gradient_shift hh e i)

theorem offset_child (m : ℕ) (u : Site) (d : ↥(box m)) :
    displacement m (width m • u + d.val) = d := by
  have he := mem_tile.mp (child_mem m u d)
  apply Subtype.ext
  change child m u d - width m • index 0 m (child m u d) = d.val
  rw [he,child,add_sub_cancel_left]

theorem offset_back (m : ℕ) (v : Site) (d : ↥(box m)) :
    displacement m ((displacement m (d.val+v)).val + -v) = d := by
  let i := index 0 m (d.val+v)
  change displacement m (d.val + v - width m • i + -v) = d
  rw [show d.val + v - width m • i + -v = width m • (-i) + d.val by rw [smul_neg]; abel]
  exact offset_child m (-i) d

def turn (m : ℕ) (v : Site) : Equiv.Perm ↥(box m) where
  toFun d := displacement m (d.val+v)
  invFun d := displacement m (d.val+ -v)
  left_inv d := offset_back m v d
  right_inv d := by simpa only [neg_neg] using offset_back m (-v) d

theorem shift_add (u v : Site) (h : regular hk) :
    shiftMap hk hh (u+v) h = shiftMap hk hh u (shiftMap hk hh v h) := by
  rw [shiftMap_add,LinearMap.comp_apply]

theorem block_sum (h : regular hk) : block hk hh h = ∑ d : ↥(box m), shiftMap hk hh d.val h := by
  rw [block,LinearMap.sum_apply,← sum_attach (box m),attach_eq_univ]

theorem regroup (R : Module.End ℝ (regular hk))
    (hr : ∀ u h, R (shiftMap hk hh (width m • u) h) = shiftMap hk hh u (R h))
    (v : Site) (h : regular hk) :
    R (block hk hh (shiftMap hk hh v h - h)) ∈ flux hk hh := by
  let X (d : ↥(box m)) := R (shiftMap hk hh d.val h)
  let Y (d : ↥(box m)) := index 0 m (d.val+v)
  have he (d : ↥(box m)) :
      R (shiftMap hk hh d.val (shiftMap hk hh v h)) =
        shiftMap hk hh (Y d) (X (turn m v d)) := by
    unfold X
    rw [← shift_add,← hr,← shift_add]
    have hi : width m • Y d + (turn m v d).val = d.val + v :=
      add_sub_cancel (width m • Y d) (d.val+v)
    rw [hi]
  rw [map_sub,map_sub,block_sum,block_sum,map_sum,map_sum]
  change _ - ∑ d, X d ∈ _
  rw [← Equiv.sum_comp (turn m v) X,← sum_sub_distrib]
  refine (flux hk hh).sum_mem fun d _ => ?_
  rw [he]
  exact flux_mem hk hh _ _

variable {hk} (e : Estimates hk)

theorem reverse_shift (u : Site) (h : regular hk) :
    LocalTest.reverse e (shiftMap hk hh (width m • u) h) =
      shiftMap hk hh u (LocalTest.reverse e h) := Subtype.ext (translate_step hk hh u h.val)

theorem advance_flux {h : regular hk} (hf : h ∈ flux hk hh) :
    advance hh e h ∈ flux hk hh := by
  suffices flux hk hh ≤ Submodule.comap (advance hh e) (flux hk hh) from this hf
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u,g,rfl⟩
  exact regroup hk hh _ (reverse_shift hh e) u g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
