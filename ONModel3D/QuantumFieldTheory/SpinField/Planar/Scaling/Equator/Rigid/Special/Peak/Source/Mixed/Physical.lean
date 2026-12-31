module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Continue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! At one primary cluster, the measured terminal planes fix the
radial scalar and the magnetic dilation. The resulting formula
uses the same physical observable and all the same positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory NonGaussian Set
open Critical Stress.Fixed
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Axis.Purity (frame)
open Axis.Purity.Insert (Grid)
open Peak.Wall (terminal tendsto_terminal)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Delete.Exterior (System)
open QFTInfra.Foundation (Config)
open Planar.Recovery.Plane (Realization)
open Equator.Quiet.Level.Disk (physical_scaling)
open Radial.Element (smooth_vacuum)
open Equator.Law (dimension)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {ω : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization μ ν.toMeasure g.Q ω Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le u hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le u hW) g.tends)))
    {X : ℕ → Observable} (A : Table u ν t X)

def Single (Δ : ℝ) : Prop :=
  ∀ {m : ℕ} (k : Fin m → Fin 2) {z : Config 2 (m+1)}, Function.Injective z →
    ∀ r > (0:ℝ), A.H _ (fields k) z = r^3 * (r^Δ)^m * A.H _ (fields k) (r • z)

local notation "C₀" => frame hν hW g.tends (realizes hν g.large hW g.speed d.heated I hI)
local notation "S₀" => motion d.stage d.heated I hI

set_option maxHeartbeats 1400000 in
theorem Table.single (hP : g.Q ∈ primaryLaws ν g.F g.p) (hx : Scalar u t X)
    {k : ℕ} {B : ℝ} (hs : System C₀ S₀ (terminal ∘ t) k B) :
    Single A (dimension g.p g.Q) := by
  obtain ⟨hd,hc⟩ := Radial.primary_dimension hν g.raw g.probe hP
  have hN : Tendsto (fun i => (terminal (t i):ℝ)/Real.exp (t i)) u (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (Real.tendsto_exp_atTop.comp g.tends)
  have he := Peak.Wall.Width.physical_evolution c hν g.raw g.vanishing g.limit hn g.large hW
    g.speed g.scale d.space d.speed d.stage d.heated I hI (M := terminal ∘ t) hN
  obtain ⟨x,hl⟩ := hx.price.label he hs Current.bounded_twist (tendsto_terminal.comp g.tends)
  intro m v z hz r hr
  refine A.continue_scale g.tends hν hx hr (a := 32) zero_lt_one v ?_ hz
  intro y hy hv
  have hV := physical_scaling c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale
    g.probe hd hc d.kinematics d.disks d.rays d.space d.speed hr
  exact A.packet_scale g hW (realizes hν g.large hW g.speed d.heated I hI) hP hx hl hn
    (smooth_vacuum g hW c hn) hd hr hV (by norm_num) v hy hv one_pos (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
