module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cubic radial reading and the ordinary magnetic packets
transform under the same physical dilation. Taking a matrix
element gives the mixed dilation identity on the packet sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory NonGaussian Real Set
open Critical Stress.Fixed
open Equator.Loop.Time.Light.Plane (Hilbert nested_le origin)
open Axis.Purity (Realizes frame)
open Axis.Purity.Insert (Grid)
open Axis.Purity.Insert.Vacuum (scaled_point scaled_clearance transport_monic)
open Axis.Dilation
open Selection.Threshold (Fiber)
open Peak.Wall (terminal)
open Peak.Wall.Width (output)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Selection.Network.Mobius.Table (clean_monic monic stretch push_monic)
open Equator.Quiet.Level.Disk (scale_keeps)
open Planar.Recovery.Plane (space)
open QFTInfra.Foundation (Point Config)
open scoped Topology InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {m : ℕ} {a ρ r : ℝ} {z : Config 2 m}

theorem packet_dilate (r a : ℝ) (z : Config 2 m) :
    packet (r*a) (r • z) = r • packet a z := by
  funext i j
  cases i using Fin.cases <;> fin_cases j <;>
    simp [packet, opposite, Insertion.axisPoint] <;> ring

theorem output_dilate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : Conjugation E) (l : Flow (Motion E)) (p : ℝ → E →L[ℂ] E)
    (hr : 0 < r) (ha : 0 < a) (x : E) :
    l (log r) (output J l p (2*a) (((2*a)^3)⁻¹ • x)) =
      r^3 • output J l p (2*(r*a)) (((2*(r*a))^3)⁻¹ • x) := by
  rw [output_smul, output_smul, ← Complex.coe_smul, map_smul, Complex.coe_smul,
    smul_smul, show r^3 * ((2*(r*a))^3)⁻¹ = ((2*a)^3)⁻¹ by field_simp]
  rw [output, output, Thermal.Dose.Transport.Physical.Heats.dilate_add,
    ← Real.log_mul hr.ne' (by positivity), show r*(2*(2*a))=2*(2*(r*a)) by ring]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "Ω" => origin hν (nested_le u hW) g.tends

variable {P : Fiber} {j : P.E → (Hilbert hν (nested_le u hW) g.tends)}
    (hj : Realizes (Reality.plane hν (nested_le u hW) g.tends) P j)
    {X : ℕ → Observable} {x : (Hilbert hν (nested_le u hW) g.tends)} {J : Conjugation (Hilbert hν (nested_le u hW) g.tends)} {l : Flow (Motion (Hilbert hν (nested_le u hW) g.tends))}
    {p : ℝ → (Hilbert hν (nested_le u hW) g.tends) →L[ℂ] (Hilbert hν (nested_le u hW) g.tends)} (A : Table u ν t X)
    (hP : g.Q ∈ primaryLaws ν g.F g.p) (hx : Scalar u t X)
    (hl : Label (frame hν hW g.tends hj) (terminal ∘ t) j J l p X 3 x)

include hP hx hl

set_option maxHeartbeats 800000 in
theorem Table.packet_value (ha : 0 < a) (k : Fin m → Fin 2)
    (hz : Function.Injective (packet a z)) (hv : ∀ i, z i ∈ Metric.ball 0 ρ)
    (hρ : 0 < ρ) (hd : 16*ρ < a) :
    A.H _ (fields k) (packet a z) =
      (⟪output J l p (2*a) (((2*a)^3)⁻¹ • x),g.op hW g.cell (monic k z) a a Ω⟫_ℂ).re := by
  have hi : Function.Injective z := fun i j he =>
    Fin.succ_injective _ (hz (by simp only [packet, Fin.cons_succ, Function.comp_apply, he]))
  exact tendsto_nhds_unique (A.packet_limit g hP ha k hz)
    (vector_limit g hW hj hx ha (hl.read _ (by positivity)) (clean_monic k hi hv) hρ hd)

set_option maxHeartbeats 1200000 in
theorem Table.packet_scale (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {ι : space g.Q →ₗᵢ[ℂ] (Hilbert hν (nested_le u hW) g.tends)} (hi : Radial.Element.SmoothVacuum g hW ι)
    {Δ : ℝ} (hs : Critical.Interaction.Scales g.Q Δ) (hr : 0 < r)
    (hV : ∀ y, l (log r) (ι y) = ι ((scale_keeps hs hr).act y))
    (ha : 0 < a) (k : Fin m → Fin 2)
    (hz : Function.Injective (packet a z)) (hv : ∀ i, z i ∈ Metric.ball 0 ρ)
    (hρ : 0 < ρ) (hd : 16*ρ < a) :
    A.H _ (fields k) (packet a z) =
      r^3 * (r^Δ)^m * A.H _ (fields k) (r • packet a z) := by
  have hi' : Function.Injective z := fun i j he =>
    Fin.succ_injective _ (hz (by simp only [packet, Fin.cons_succ, Function.comp_apply, he]))
  have hz' : Function.Injective (packet (r*a) (r • z)) := by
    rw [packet_dilate]
    exact (smul_right_injective (Point 2) hr.ne').comp hz
  have hv' (i) : (r • z) i ∈ Metric.ball 0 (r*ρ) := scaled_point hr (hv i)
  have h₁ := (transport_monic g hW hn hs hr hi hV k hi' hv hρ hd).2
  have h₂ := scaled_clearance hr hd
  have h₃ : Function.Injective (r • z) := (smul_right_injective (Point 2) hr.ne').comp hi'
  have hc := clean_monic k h₃ hv'
  rw [stretch, push_monic, Fin.prod_const] at h₁
  change l (log r) _ = g.op hW g.cell (((r^Δ)^m) • monic k (r • z)) _ _ Ω at h₁
  rw [g.op_smul hW g.follows_cell (mul_pos hr hρ).le hc h₂ h₂, _root_.smul_apply] at h₁
  rw [A.packet_value g hW hj hP hx hl ha k hz hv hρ hd, ← packet_dilate,
    A.packet_value g hW hj hP hx hl (mul_pos hr ha) k hz' hv' (mul_pos hr hρ) h₂,
    ← (l (log r)).inner_map_map, h₁, output_dilate J l p hr ha, ← Complex.coe_smul,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
