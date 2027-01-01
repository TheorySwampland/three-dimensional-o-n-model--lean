module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Top

/-! Identify the given group action and block operator with those
of the physical model. The exterior observations identify its full
low-energy kernel, including the modes below energy three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice

open Filter Finset MeasureTheory Reference Carrier
open Critical NonGaussian
open Meet.Reading (Hilbert)
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Packet.Field.Low (Observation Outer)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open LocalTest (regular)
open Carrier.Spin.Signal (SeriesBounds Observes symmetricSubspace advance_symmetric series_symmetric)
open scoped Classical Topology

variable {A F : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ}
    {v : Model Q Δ m A} {w : space Q Δ}

open Spectrum (Admitted)
open Carrier.Balance (FixedOn NormLE)
open Carrier.Contact (model_positive)

variable {V : Hilbert v.q} {n a k t r : ℕ} {C D : ℝ}

theorem regular_of_fixed (h : FixedOn (base v).strict n V) : V ∈ regular v.fixed :=
  Meet.Restart.Layer.supported_regular v.fixed (N := n+1) (h n le_rfl)

set_option maxRecDepth 4096 in
theorem operator_eq (v : Model Q Δ m A) (g : Recovery.Letter.Restart.Symmetry.Group3)
    (V : Hilbert v.q) :
    v.U.operator g V = ((base v).symmetric.action (base v).respects).operator g V := by
  let U := (base v).symmetric.action (base v).respects
  have hh : v.U.act g = U.act g := by
    rw [Meet.Restart.Layer.Cubic.act,v.sites]
    rfl
  refine Lp.ext ((v.U.operator_ae g V).trans ?_)
  rw [hh]
  exact (U.operator_ae g V).symm

theorem admitted_mem {X : regular v.fixed} (h : Admitted (base v) X.val) :
    X ∈ v.U.Sym v.fixed := by
  refine ⟨h.centered,fun g => Subtype.ext ?_⟩
  rw [Meet.Restart.Layer.Cubic.onTest_apply,operator_eq]
  have ht := Passage.project_invariant (base v).symmetric (base v).respects g X.val
  change ((base v).symmetric.action (base v).respects).operator g ((base v).project X.val) =
    (base v).project X.val at ht
  rwa [h.invariant] at ht

theorem supported (h : FixedOn (base v).strict n V) (ha : Admitted (base v) V) :
    V ∈ symmetricSubspace v :=
  ⟨⟨V,regular_of_fixed h⟩,admitted_mem ha,rfl⟩

theorem supported_seed {f : Frame (base v) F} (h : f.Coordinates a n C) (z : F) :
    f.seed z ∈ symmetricSubspace v :=
  supported (h.support z) (h.admitted z)

theorem stationary_power (v : Model Q Δ m A) (X : regular v.fixed) (t : ℕ) :
    ((base v).step^t) X.val = (v.power t X).val := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ',mul_apply_eq_comp,ih]
    simp only [Selection.Letter.Packet.Field.Model.power,pow_succ',mul_apply_eq_comp]
    exact Carrier.Spin.Signal.stationary_step v.homogeneous (model_positive v) v.estimates _

def Zero (v : Model Q Δ m A) (V : Hilbert v.q) : Prop :=
  ∀ d ≤ (3:ℝ), ∀ w ∈ fixedEigen v.system v.orthogonal d,
    ∀ o : Observation v d w, Observes o V 0

theorem Zero.remainder {X : regular v.fixed} (h : Zero v X.val)
    (he : Outer v) (hx : X ∈ v.U.Sym v.fixed) : X ∈ v.remainder := by
  obtain ⟨l,n,z,y,t,hz,_,hy,hb⟩ := Selection.Letter.Packet.Field.Low.basis v.system v.orthogonal
  let b := fun i => (he.observe le_rfl (hz i)).some
  let c := fun i => (he.observe (hy i).2.1.le (hy i).2.2).some
  have hp := v.U.project_of_mem v.estimates X hx
  have hu {d : ℝ} (hd : d ≤ 3) {w : space Q Δ} (hw : w ∈ fixedEigen v.system v.orthogonal d)
      (o : Observation v d w) : o.read (v.U.I v.fixed (v.U.C v.estimates X)) = 0 := by
    obtain ⟨Y,hY,hy'⟩ := h d hd w hw o
    rwa [hp,show X=Y from (Subtype.ext hY).symm]
  refine Selection.Letter.Packet.Field.Low.Observation.remainder b c hb ⟨hp,?_⟩
  exact Prod.ext (funext fun i => hu le_rfl (hz i) (b i))
    (funext fun i => hu (hy i).2.1.le (hy i).2.2 (c i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice
end
