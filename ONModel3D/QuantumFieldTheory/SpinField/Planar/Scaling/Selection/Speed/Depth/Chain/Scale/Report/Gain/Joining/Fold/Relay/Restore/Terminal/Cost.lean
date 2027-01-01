module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
import Mathlib.Tactic.Positivity

/-! The same local error gives a charged first moment for the finite law and a bound on the prediction in its own free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Block (region)
open Recovery.Layer.Band.Tree (combine iterate)
open TreeJet (Model Kernel Measured)
open TreeJet.Replace (relocate)
open TreeJet.Thick (forecast)
open TreeJet.Elevation (height)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Sensor A 0 L} {S : Finset Site} {Q : Model (↥S → A)}
    {W : Kernel (↥S → A) J} {V : Kernel (↥S → A) I}
    {F G X : Observable} {z : Site} {U : Finset Site} {H : ℝ}

theorem sub_test (hf : Test F B) (hg : Test G C) : Test (F-G) (B+C) :=
  ⟨hf.1.sub hg.1,fun σ => (abs_sub _ _).trans (add_le_add (hf.2 σ) (hg.2 σ))⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem sub_forecast (W : Kernel (↥S → A) J) (P : Sensor A 0 L) (y : Site)
    (hf : Test F B) (hg : Test G C) :
    forecast ν (atWall W P y) (F-G) =
      forecast ν (atWall W P y) F - forecast ν (atWall W P y) G := by
  funext o
  simp only [forecast,Pi.sub_apply,mul_sub]
  rw [integral_sub (((wall_test W P y o).mul hf).integrable _)
    (((wall_test W P y o).mul hg).integrable _),sub_div]

theorem contraction (hν : IsFreeBoundaryState betaChi ν)
    (hq : Measured P ν Q) (W : Kernel (↥S → A) J) (y : Site)
    (hc : Cube.Cost ν H) (hH : 0 ≤ H) (hn : 1 ≤ n)
    (hf : Test F B) (hg : Test G C) (hη : 0 ≤ η) (h : Cube.Good n (F-G) η) (z : Site) :
    ∑ o, Q.charge W o *
      |forecast ν (atWall W P y) (relocate z F) o -
       forecast ν (atWall W P y) (relocate z G) o| ≤ H*η := by
  have hr := TreeJet.Thick.difference_sum (wall_test W P y)
    (fun i σ => W.obs_nonneg P i _) (fun σ => W.obs_total P _)
    (hf.comp (StatisticalMechanics.continuous_shift z).measurable) (hg.comp (StatisticalMechanics.continuous_shift z).measurable) ν
  simp_rw [wall_charge hν hq] at hr
  exact hr.trans (TreeJet.Thick.first_moment (Magnet.second hc hn h z) (mul_nonneg hH hη))

theorem free_first (h : Cube.Good n X B) (hB : 0 ≤ B) :
    (∫ σ, |X σ| ∂(freeCube n).toMeasure) ≤ B := by
  have hb := IsBoundedObservable.of_continuous h.1
  have hh : Meet.Marker.Second (freeCube n).toMeasure X B :=
    ⟨MemLp.of_bound h.1.measurable.aestronglyMeasurable hb.2.choose
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hb.2.choose_spec σ)), h.2.2⟩
  exact TreeJet.Thick.first_moment hh hB

theorem free_price (hc : TreeJet.Replace.Cost C) (hC : 0 ≤ C)
    (hn : 0 < n) (hd : 2*n ≤ d) (hz : z ∈ box d)
    (hx : Cube.Good n X B) (hB : 0 ≤ B)
    (hf : IsBoundedObservable F)
    (hh : wallReading (freeCube d) (F - relocate z X) d ≤ H) :
    prediction F d ≤ H + C*B := by
  have hu := IsBoundedObservable.of_continuous hx.1
  have hv : IsBoundedObservable (relocate z X) := hu.translate _
  have hw : PreservesWall (freeCube d) d := wallKernel_preserves (by omega : 0 < d)
  have he := hw.add_le ((hf.sub hv).integrable _) (hv.integrable _)
  rw [sub_add_cancel] at he
  rw [prediction_wall hf.1]
  exact he.trans (add_le_add hh ((hw.bound (hv.integrable _)).trans
    ((hc hn hd hz hu hx.2.1).trans (mul_le_mul_of_nonneg_left (free_first hx hB) hC))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
