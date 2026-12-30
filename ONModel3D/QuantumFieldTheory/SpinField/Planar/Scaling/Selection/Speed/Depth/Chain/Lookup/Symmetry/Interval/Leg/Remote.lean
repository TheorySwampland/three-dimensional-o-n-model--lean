module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line

/-! One compact exterior test, common to both colors, all readers
and all odd scale ratios, extracts the scalar with no extra factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical MeasureTheory Filter Stress NonGaussian Reference
open Selection.Letter.Packet.Field (marker)
open Selection.Letter.Packet.Field.Radial (System of_measured)
open Selection.Letter.Packet.Sensor (D)
open Equator.Rigid (normalizedLaw normalizedKernel Measured cluster_orthogonal)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fusion.Odd (Full)
open scoped Topology

variable {B : ℕ} {Q : FieldLaw 2} {Δ d : ℝ} {A : Type} [Fintype A]
    {φ : Group3 →* Equiv.Perm A} {W : Reader (A × Tag.Bits)}

theorem Cell.remote (s : System Q Δ) (h : Cell (bits φ) W)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hf : Full (normalizedKernel Q) Δ) (hd : 0 ≤ Δ) (hB : 1 < B) (hodd : _root_.Odd B)
    (i : Fin 2) (a : Detector d) :
    Tendsto (fun n : ℕ => ((B:ℝ)^n)^Δ *
      (∫ ω, marker W i (D Δ ((B^n-1)/2) ω) * ω (componentTest i (a.probe Δ))
        ∂(normalizedLaw Q).toMeasure)) atTop (𝓝 (coefficient s W)) := by
  have ht := h.power_pair s ho hf hd hB hodd i (a.atom i)
  rw [a.pair s,ite_eq_left rfl,mul_one] at ht
  refine ht.congr fun n => ?_
  rw [mul_assoc,← integral_const_mul]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun ω => ?_))
  rw [a.probe_apply,mul_left_comm]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem remote (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Measured ν S p) (d : ℝ) :
    let Δ := Equator.Law.dimension p Q
    let s := of_measured hν hS hp hw hQ
    ∃ ψ : RealTest, HasCompactSupport ⇑ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x ∈ tsupport ⇑ψ, d < ‖x‖) ∧
      (∫ x, ψ x * Critical.Interaction.radius x ^ (-(2*Δ))) = 1 ∧
      ∀ {A : Type} [Fintype A] {φ : Group3 →* Equiv.Perm A} {W : Reader (A × Tag.Bits)},
      Cell (bits φ) W → ∀ B : ℕ, 1 < B → _root_.Odd B → ∀ i,
      Tendsto (fun n : ℕ => ((B:ℝ)^n)^Δ *
        (∫ ω, marker W i (D Δ ((B^n-1)/2) ω) * ω (componentTest i ψ)
          ∂(normalizedLaw Q).toMeasure)) atTop (𝓝 (coefficient s W)) := by
  intro Δ s
  obtain ⟨a⟩ := detector d
  obtain ⟨hl,_,hf⟩ := Depth.Radial.Magnetic.Spin.measured hν hS hp hw hQ
  have ho := Thermal.Infrared.Wedge.Kernel.scaled_orthogonal (cluster_orthogonal hν hS hQ) (gain Q)
  refine ⟨a.probe Δ,a.probe_compact Δ,a.probe_nonneg Δ,fun _ => a.probe_far,a.normalization Δ,?_⟩
  intro A _ φ W h B hB hodd i
  exact h.remote s ho hf ((by norm_num : (0:ℝ) ≤ 1/2).trans hl.le) hB hodd i a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
