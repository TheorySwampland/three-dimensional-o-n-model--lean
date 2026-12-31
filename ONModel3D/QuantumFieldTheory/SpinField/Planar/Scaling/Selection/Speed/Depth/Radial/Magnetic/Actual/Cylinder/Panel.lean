module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Piece

/-! Recover each finite row directly on the regular test space.
The panel extraction at radius n reads every increment through n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test Row normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} (hk : K.push q = q)

def tab (n : ℕ) : Hilbert q →ₗ[ℝ] Test A n :=
  LinearMap.pi fun x => ((source hk).average (box n) x).toLinearMap

theorem tab_expand (hn : r ≤ n) (f : Test A r) :
    tab hk n ((Hilbert.tests q).expand (box r) f) = lift hn f :=
  funext ((source hk).average_expand (Critical.Cut.box_subset hn) f)

theorem tab_self (f : Test A n) :
    tab hk n ((Hilbert.tests q).expand (box n) f) = f :=
  tab_expand hk le_rfl f

def inject (n : ℕ) : Test A n →ₗ[ℝ] regular hk where
  toFun f := ⟨(Hilbert.tests q).expand (box n) f,
    supported_regular hk (N := n+1) ((source hk).localize_expand (Subset.refl _) f)⟩
  map_add' f g := Subtype.ext (by
    change (Hilbert.tests q).expand (box n) (f+g) = (Hilbert.tests q).expand (box n) f +
      (Hilbert.tests q).expand (box n) g
    simp only [Tests.expand,Pi.add_apply,add_smul,sum_add_distrib])
  map_smul' b f := Subtype.ext (by
    change (Hilbert.tests q).expand (box n) (b • f) = b • (Hilbert.tests q).expand (box n) f
    simp only [Tests.expand,Pi.smul_apply,smul_eq_mul,smul_sum,mul_smul])

theorem inject_lift (hn : r ≤ n) (f : Test A r) : inject hk n (lift hn f) = inject hk r f :=
  Subtype.ext ((Hilbert.tests q).expand_refine (Critical.Cut.box_subset hn) f).symm

def slice (n : ℕ) : Hilbert q →ₗ[ℝ] Test A n :=
  (tab hk n).comp ((source hk).slice cubes n).toLinearMap

theorem slice_expand (n : ℕ) (f : Hilbert q) :
    (Hilbert.tests q).expand (box n) (slice hk n f) = (source hk).slice cubes n f := by
  obtain ⟨g,hg⟩ := (source hk).slice_expand cubes n f
  rw [(Hilbert.tests q).expand_refine (Actual.Reverse.cube_bound n)] at hg
  rw [slice,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,hg,tab_self]

theorem slice_lift (hn : r ≤ n) (f : Hilbert q) :
    tab hk n ((source hk).slice cubes r f) = lift hn (slice hk r f) := by
  conv_lhs => rw [← slice_expand hk]
  exact tab_expand hk hn _

theorem slice_norm (n k : ℕ) (f : Hilbert q) :
    normAt q k (slice hk n f) = lpNorm ((source hk).slice cubes n f) k q.toMeasure := by
  rw [normAt,slice_expand]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
