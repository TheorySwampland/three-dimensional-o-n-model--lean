module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean

/-! Both kinds of conditioning leave the constant and the
stationary mean fixed. A one-site derivative has zero conditional
and unconditional mean. -/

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
open scoped RealInnerProductSpace

theorem condition_mean (i : Site) (f : Hilbert q) :
    (source hk).law (condition q i f) = (source hk).law f := by
  change ⟪(Hilbert.tests q).one,condition q i f⟫ = ⟪(Hilbert.tests q).one,f⟫
  have he : ∑ x, (Hilbert.tests q).word ∅ x = (Hilbert.tests q).one := by
    simpa only [cut_one] using partition ∅ (Hilbert.tests q).one
  rw [← he,sum_inner,sum_inner]
  exact sum_congr rfl fun x _ => condition_inner (notMem_empty i) x f

variable {hk} (e : Estimates hk)

theorem reverse_unit : LocalTest.reverse e (unitTest e) = unitTest e :=
  Subtype.ext (constant hk)

theorem reverse_mean (h : regular hk) :
    average hk (LocalTest.reverse e h) = average hk h :=
  Orbit.mean hk h.val

theorem eliminate_unit (i : Site) : eliminate e i (unitTest e) = unitTest e :=
  Subtype.ext (condition_one i)

theorem eliminate_mean (i : Site) (h : regular hk) :
    average hk (eliminate e i h) = average hk h :=
  condition_mean hk i h.val

theorem gradient_mean (i : Site) (h : regular hk) :
    average hk (gradient hh e i h) = 0 := by
  change average hk (touch hk hh i h - eliminate e i (touch hk hh i h)) = 0
  rw [map_sub,eliminate_mean,sub_self]

theorem eliminate_gradient (i : Site) (h : regular hk) :
    eliminate e i (gradient hh e i h) = 0 := by
  change eliminate e i (touch hk hh i h - eliminate e i (touch hk hh i h)) = 0
  rw [map_sub,eliminate_idem,sub_self]

theorem gradient_unit (i : Site) : gradient hh e i (unitTest e) = 0 :=
  gradient_one hh e i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
