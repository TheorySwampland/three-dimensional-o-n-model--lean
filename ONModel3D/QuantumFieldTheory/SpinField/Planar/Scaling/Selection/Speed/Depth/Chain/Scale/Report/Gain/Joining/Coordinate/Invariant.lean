module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Center

/-! The symmetric table itself is independent of the probability
law once selected. Only the constant to subtract has to change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Balance (FixedOn fixed_expand)
open Carrier.Spin (carryWord)
open Spectrum (Base Admitted)
open Packet.Scene (word expand_word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N : ℕ} {q : Letters A} {L : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Base β L q} {V : Hilbert q}

def Invariant (β : Group3 →* Equiv.Perm A) (f : Word A n → ℝ) : Prop :=
  ∀ a y, f (carryWord β a n y) = f y

def symmetrize (x : Base β L q) (n : ℕ) :
    (Word A n → ℝ) →ₗ[ℝ] (Word A n → ℝ) :=
  LinearMap.pi fun y => ((Hilbert.sample q x.strict).average (box n) y).toLinearMap.comp
    (x.project.toLinearMap.comp (Meet.Correction.expand (Hilbert.tests q) (box n)).toLinearMap)

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem symmetrize_apply (x : Base β L q) (g : Word A n → ℝ) :
    symmetrize x n g = word x n (x.project ((Hilbert.tests q).expand (box n) g)) := by
  funext z
  simp only [symmetrize,LinearMap.pi_apply,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,Meet.Correction.expand_apply,Packet.Scene.word]

theorem symmetrize_invariant (x : Base β L q) (g : Word A n → ℝ) :
    Invariant β (symmetrize x n g) := by
  rw [symmetrize_apply]
  change Invariant β (Joining.Transport.reading x.strict n
    (x.symmetric.projection x.respects ((Hilbert.tests q).expand (box n) g)))
  rw [Joining.Transport.projected_reading x.symmetric x.respects x.strict]
  exact Carrier.Tier.average_carry β _ n

theorem symmetrize_expand [Nonempty A] (x : Base β L q) (g : Word A n → ℝ) :
    (Hilbert.tests q).expand (box n) (symmetrize x n g) =
      x.project ((Hilbert.tests q).expand (box n) g) := by
  rw [symmetrize_apply]
  symm
  apply expand_word
  intro i hi
  rw [x.project_box,fixed_expand x.strict g i hi]

def centered (x : Base β L q) (n : ℕ) : (Word A n → ℝ) →ₗ[ℝ] Hilbert q :=
  (LinearMap.id - x.mean.toLinearMap.smulRight (Hilbert.tests q).one).comp
    (Meet.Correction.expand (Hilbert.tests q) (box n)).toLinearMap

theorem centered_apply (x : Base β L q) (g : Word A n → ℝ) :
    centered x n g = Joining.Projection.fluctuation x.strict ((Hilbert.tests q).expand (box n) g) := by
  change Joining.Projection.fluctuation x.strict
    (Meet.Correction.expand (Hilbert.tests q) (box n) g) = _
  rw [Meet.Correction.expand_apply]

theorem centered_eq (x : Base β L q) (g : Word A n → ℝ) :
    centered x n g = Passage.centered q n g := by
  rw [centered_apply]
  exact Joining.Projection.centered_word x.strict g

theorem centered_fixed (x : Base β L q) (g : Word A n → ℝ) :
    FixedOn x.strict n (centered x n g) := by
  rw [centered_eq,Passage.centered]
  exact fixed_expand x.strict _

theorem centered_admitted (x : Base β L q) {g : Word A n → ℝ} (h : Invariant β g) :
    Admitted x (centered x n g) := by
  constructor
  · rw [centered_apply]
    exact Joining.Projection.mean_zero _ _
  rw [centered_eq,Passage.centered,Base.project]
  apply Joining.Transport.project_expand
  intro a y
  rw [h a y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
