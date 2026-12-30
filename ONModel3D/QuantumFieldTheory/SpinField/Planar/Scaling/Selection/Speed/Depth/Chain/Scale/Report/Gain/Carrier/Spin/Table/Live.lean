module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Weights
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Restart
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Fixed

/-! The actual sensor probabilities of finite words converge in mean
square on any realization of the terminal field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table

open Spin.Joint
open Critical Reference MeasureTheory Filter Stress NonGaussian
open Selection.Letter.Packet.Field (probability rebase Model)
open Selection.Letter.Packet.Field.Push (probability_abs measurable_probability)
open Meet.Restart (joint)
open Recovery.Plane (Realization)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Transfer (Square)
open Equator.Rigid (normalizedLaw axialUnit)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "M" => Meet.Restart.mesh

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {S : LatticeFamily} {p : RealTest}
    {Δ : ℝ} {c : Spacing} {L m N n : ℕ} {j : ℕ → ℕ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d ξ θ τ δ t : ℝ} {g : ↥(box n) → RealTest} {β : Group3 →* Equiv.Perm A}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {v : Model Q Δ m (A × Tag.Bits)}
    {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}

local notation "z₀" => (width m:ℝ)^Δ
local notation "K₀" => Lookup.channel ψ f g m z₀ D
local notation "U₀" => Meet.Restart.Tagged.reader h ψ ξ
local notation "P₀" => Lookup.masked hν hS h hψ (accepted ν g m z₀ t L) ξ g m z₀ D L

theorem live_square (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (joint hν S p Q c).NeBot) (hm : 0 < m)
    (u : Lookup.Rule hν hS h hψ ξ θ τ g m z₀ t D)
    (ha : ∀ᶠ i in axis ν S p Q m L, accepted ν g m z₀ t L i)
    (hK : v.K = K₀)
    (hx : ∃ W, v.W = rebase Q c W ∧ Selection.Letter.Packet.Sensor.Approaches
      (Q.map fun ω => c.val • ω) (fun j => (Selection.Letter.Packet.Sensor.step Δ v.K)^[j]
        U₀) W) : Accompanies hν S p Q m L v.W P₀ := by
  obtain ⟨W,hW,hx⟩ := hx
  rw [hK] at hx
  have hU : FiniteReader U₀ := vector (Tag.tests ψ f) (Tag.channel e R ξ)
    (Tag.channel_continuous e R ξ h.continuous)
  rw [hW]
  intro j hj
  refine Restarts.accompanies (L := L) (P := P₀) ?_ hS hp hQ v.system hc hm hU hx hj
  intro N y
  obtain ⟨H,hH,hpin⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  have hr := Meet.Restart.Tagged.summable_allowance.tendsto_atTop_zero.const_mul
    ((box N).card * Real.sqrt H)
  rw [mul_zero] at hr
  refine ⟨_,hr,fun k => ?_⟩
  have hlarge : ∀ᶠ i in axis ν S p Q m L, k ≤ i :=
    (eventually_ge_atTop k).filter_mono inf_le_left
  have hall : ∀ᶠ i in axis ν S p Q m L, ∀ l ∈ Finset.range (k+1), accepted ν g m z₀ t L (i-l) :=
    (eventually_all_finset _).mpr fun l _ =>
      ((fixed_back hν hS hp hQ (Meet.Restart.scales v.system.covariance)
        (log_width hm) (Real.log (width L)) l)).eventually ha
  filter_upwards [hlarge,hall] with i hi he
  have hbound := Table.restart_control u hH hpin Δ y (L := L) hi
    (fun l hl hl' => by
      simpa only [Nat.sub_sub_self hl'.le] using he (i-l) (Finset.mem_range.mpr (by omega)))
  exact hbound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table
