module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Apply the exterior estimate obtained from stress contours. Select the
price and the thermal tests on a single physical realization of each
integer sequence before varying its probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical NonGaussian Filter MeasureTheory
open Equator.Rigid (Measured)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Strong.Mesh (field)
open Eliminate.Origin (Middle)
open Letter.Packet.Field.Radial (System)
open Thermal.Dose.Transport.Physical (fiber realizes motion contour_at)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open Thermal.Exclusion.Delete.Exterior.Shell
open Equator.Rigid.Special.Axis.Purity (frame)
open Equator.Loop.Time.Light.Plane (nested_le Hilbert)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {M A q Δ : ℝ} {m n : ℕ}

def Samples (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (p : RealTest) (Q : FieldLaw 2) (M : ℝ) (m : ℕ) : Prop :=
  ∀ {N : ℕ → ℕ} (hr : Uniqueness.Realizes ν S p N Q) {a : ℕ → Spacing}
    (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (he : ∀ i, (a i).val = (Real.exp (Real.log (N i)))⁻¹),
    ∃ (ρ : Measure Planar.Recovery.Block.Coupling.Space) (_ : IsProbabilityMeasure ρ)
      (π : ℕ → Planar.Recovery.Block.Coupling.Space → SpinConfiguration 2)
      (G : Planar.Recovery.Block.Coupling.Space → Field 2)
      (c : Realization ρ ν.toMeasure Q π G (fun i => field S (probeUnit ν S p) (a i)))
      (U : Ultrafilter ℕ) (W : Ultrafilter (ℕ × ℕ))
      (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
      (d : Surface c hν hS ha hl hn hu hW (log_top hr) he),
      ∃ (I : Submodule ℂ (Hilbert hν (nested_le U hW) ((log_top hr).mono_left hu)))
        (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) ((log_top hr).mono_left hu)))),
        Contours (frame hν hW ((log_top hr).mono_left hu)
          (realizes hν hu hW (log_top hr) d.heated I hI)) (motion d.stage d.heated I hI) N M m ∧
        Uniqueness.Checks ν S p Q (fiber d.heated I hI)

variable {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}

theorem Samples.available (hs : Samples hν hS p Q M m)
    (hm : 4 ≤ m) (h : Contours.Uniform.{0,0,0} M A m) : Available hν hS p Q A m := by
  intro N hr a ha hl hn he
  obtain ⟨ρ,hρ,π,G,c,U,W,hu,hW,d,I,hI,hc,hcheck⟩ := hs hr ha hl hn he
  exact ⟨ρ,hρ,π,G,c,U,W,hu,hW,d,I,hI,contour_at c hν hS ha hl hn hu hW
    (log_top hr) he d I hI (log_ratio hr) h hm hc,hcheck⟩

theorem eliminate_of_contours (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ)
    (hheat : Uniqueness.ThermalInput ν S p hS)
    (hs : ∃ M ≥ (0:ℝ), ∀ᶠ m in atTop, Samples hν hS p Q M m) :
    ∃ R : Spacing, R.val < 1/4096 ∧ ∃ C ≥ (0:ℝ), Middle ν S p Q R C ∧
      ∃ D ≥ (0:ℝ), ∃ q > (3:ℝ), Hidden hν S p Q R (2/R.val) q D := by
  obtain ⟨M,hM,h⟩ := hs
  obtain ⟨A,hA,h'⟩ := Contours.uniform.{0,0,0} Current.bounded_twist hM
  refine eliminate_of_system hν hS hp hw hQ s hheat ⟨A,hA.le,?_⟩
  filter_upwards [eventually_ge_atTop 4,h,h'] with m hm hs' hu using hs'.available hm hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end
