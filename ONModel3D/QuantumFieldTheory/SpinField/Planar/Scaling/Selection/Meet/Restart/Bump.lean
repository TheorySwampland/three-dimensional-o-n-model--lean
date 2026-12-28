module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured

/-! Choose the magnetic rule once, before the depth and width of
the finite restart. Small perturbations of the same rule at the
terminal scale pass the required local free-box comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference Critical NonGaussian Threshold MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Letter
open Recovery.Layer.Band (domain)
open Equator.Window

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

def Stable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {U : Reader A} (hU : Tight U) (d ε : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ j : ℕ, 4 ≤ j → ∀ Q : Recovery.Letter.Sensor A 0 L,
    Q.Close (sensor hU hS (boxUnit hν) L) (domain j) d → Q.Small j (domain j) ε

theorem stable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hA : Ramp.Shell.Average ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (U : Reader A) (hU : Tight U) (d : ℝ), Regular U ∧ 0 < d ∧ Stable hν hS hU d ε := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Thermal.Length.Remote.growth Current.bounded_twist
  have hb : ∀ n, Charge.Regular (boxSum ν) (3/2 + η) c⁻¹ n := by
    rw [free_unique hν (XY.freeState_free betaChi_pos.le)]
    exact hg.regular hc
  obtain ⟨q,r,m,Z,P,t,f,d,hq,hr,hm,_,hf,hd,h⟩ :=
    Bump.stable hν Current.bounded_twist hη (inv_pos.mpr hc) hb hA hε
  let R := Bump.channel P r m
  let U := Vector.reader f R (Bump.channel_continuous P r hm)
  have hU : Tight U := Vector.tight f R (Bump.channel_continuous P r hm) (hf.zero hq hr)
  refine ⟨P.Alphabet (Piece.Row q r × Fin 2),inferInstance,inferInstance,inferInstance,
    U,hU,d,Vector.regular f R (Bump.channel_continuous P r hm),hd,?_⟩
  filter_upwards [h] with L hl j hj Q hQ
  refine hl 0 j hj Q ?_
  have he := Bump.sensor_eq P ν hS hf hq hr m L (Q := sensor hU hS (boxUnit hν) L)
  refine he ?_ ▸ hQ
  intro σ i
  rw [Vector.sensor_read f R (Bump.channel_continuous P r hm) (hf.zero hq hr),box_factor]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
