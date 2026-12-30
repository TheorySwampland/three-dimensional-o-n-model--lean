module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Symmetric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured

/-! Retain the finite sine experiment used for the initial magnetic
reader, together with its exact action on the alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common

open MeasureTheory StatisticalMechanics Filter NonGaussian Critical Stress
open Threshold StatisticalMechanics.PhaseDiagram Equator.Window
open Recovery.Letter Recovery.Letter.Restart.Symmetry Recovery.Layer.Match
open Piece (Row)
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {η : ℝ}

def HarmonicStart {q r : ℕ} {A : Type} [Fintype A] (R : Tag.Vector (Row q r) → Law A) : Prop :=
  ∃ (U : Tag.Vector (Row q r) → Law A) (l : ℕ) (s : ℝ), 0 < s ∧ R = Harmonic.rule U l s

theorem initial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hη : 0 < η) :
    ∃ (c : Spacing) (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (_ : Nonempty A) (f : Row q r → RealTest)
      (R : Tag.Vector (Row q r) → Law A) (e : Tag.Gain) (d : ℝ)
      (_ : Tag.Fits ν η f R e d) (ρ : Group3 →* Equiv.Perm A),
      Adapted f R ρ ∧ HarmonicStart R ∧ (joint hν S p Q c).NeBot ∧
      ∃ ψ : RealTest, Pack.Probe (Q.map (fun ω => c.val • ω)) ψ ∧ Invariant ψ := by
  obtain ⟨c,hc⟩ := joint_neBot hν hS hp hQ
  obtain ⟨ψ,hψ,hi⟩ := Recovery.Letter.Restart.Symmetry.probe
    (nondegenerate_map_smul (cluster_unit hν hS hp hQ).1 c.property)
  obtain ⟨η',hη',c',hc',_,_,hg'⟩ := Thermal.Length.Remote.growth Current.bounded_twist
  have hreg : ∀ s, Charge.Regular (boxSum ν) (3/2 + η') c'⁻¹ s := by
    rw [free_unique hν (XY.freeState_free betaChi_pos.le)]
    exact hg'.regular hc'
  obtain ⟨e,d,hd,he⟩ := Tag.reserve hη
  obtain ⟨q,r,m,T,P,t,f,l,s,a,hq,hr,ht,hf,hu,hs,ha,h⟩ :=
    bumped hν Current.bounded_twist hη' (inv_pos.mpr hc') hreg (Ramp.Shell.average_free hν) (half_pos hη)
  let U := shifted P q r m
  let R := Harmonic.rule U l s
  refine ⟨c,q,r,(P.power (Piece.Index q)).Alphabet (Row q r × Fin 2),
    inferInstance,inferInstance,inferInstance,(R 0).nonempty,f,R,e,d,
    ⟨hq,hr,⟨t,ht,hf⟩,Harmonic.stable U l hs,Harmonic.continuous U l s,
      Harmonic.analytic U l s,fun _ ht => Harmonic.tagged_bounds U l e hs ht,hd,?_⟩,
    report P q r,⟨hu,fun g => Signed.harmonic (shifted_action P q r m g) l s⟩,⟨U,l,s,hs,rfl⟩,
    hc,ψ,hψ,hi⟩
  filter_upwards [h] with L hl b n hn X Y u hX hY
  have hm := hl b n hn _ (Sensor.Close.self _ _ ha.le)
  exact he (R 0) u hm hX hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common
end
