module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Witness
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Use the charged disk on the same realization as the physical
plane. The remaining phase samples are taken only at the near
endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Critical Uniqueness
open scoped Classical Topology
open Selection.Threshold (Fiber)
open NonGaussian (betaChi)
open Exclusion Exclusion.Detection Exclusion.Detection.Positive Exclusion.Detection.Positive.Cross
open Signed (Sector Label)
open Mixing (spin RegularHeat Order)
open Delete.Exterior (limits Motion System PointField)

variable {ι : Type} {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ι} {j : ι → ℕ} {P : Fiber}
    [CompleteSpace P.E] {C : ℝ → Frame P (U : Filter ι)}
    {R : Label Γ → Requirement P (U : Filter ι) (u ∘ j)}
    {H : Sector P Γ} {Y : H.Family C R} {k : Label Γ}
    {V : Ultrafilter (ℝ × ℕ × ι)} {A : Frame P (U : Filter ι)} {G : Motion P}
    {J : ℕ} {B Δ : ℝ}

theorem Refined.of_phase
    (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hj : Tendsto j ↑U atTop)
    (hV : (V : Filter (ℝ × ℕ × ι)) ≤ limits (U : Filter ι) atTop)
    (ho : H.Planes Y k h (V.map Prod.snd)) (hs : System A G (u ∘ j) J B)
    (hh : RegularHeat P) (hc : G.Charge (H.charge k) (H.adjoint k))
    (hd : Order P (H.charge k)) (hf : G.Forward (P.bottom (H.charge k)) (P.ground (H.charge k)))
    (hk : PointField A (G.orbit (P.bottom (H.charge k)) (P.ground (H.charge k)))
      (P.bottom (H.charge k)) (Y k).K)
    (hr : ∀ t > (0:ℝ), Tendsto (fun i => dist
      (spin (A.lift i (G.orbit (P.bottom (H.charge k)) (P.ground (H.charge k)) t)))
      (A.lift i (G.orbit (P.bottom (H.charge k)) (P.ground (H.charge k)) t))) ↑U (𝓝 0))
    (hz : Phase.Samples h A G (P.ground (H.charge k)) (Y k).K (P.bottom (H.charge k)) Δ) :
    Refined h Δ (P.bottom (H.charge k)) := by
  obtain ⟨hm,hb,hg,hz'⟩ := Phase.witness h hν hS hp hj Current.bounded_twist
    hV ho hs hh hc hd hf hk hr hz
  exact .of_marks (H.positive k) ((Delete.Exterior.lift hj).mono_left hV) hm hb hg hz'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
