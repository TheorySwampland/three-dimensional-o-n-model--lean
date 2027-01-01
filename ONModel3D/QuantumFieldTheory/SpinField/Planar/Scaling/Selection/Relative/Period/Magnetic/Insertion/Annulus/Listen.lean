module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Compensate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Total
import Mathlib.Tactic.Linarith

/-! Arbitrary real observations of a plain insertion are continuous off the old points. Read each finite shell by its vector total. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Letter.Period.Magnetic.Short (Cloud origin region locations tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Smooth (kernel neutral)
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior Interior moment)
open scoped Matrix

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)
local notation "Φ" => Pair.jetRead a M (lower a M ψ)
local notation "I₃" => Band.EnergyIndex v 3 3
local notation "E₀" => Short.Cubic.embedding M U Φ w
local notation "T₀" => Short.Cubic.transfer M U Φ

open MeasureTheory
open QFTInfra.Foundation (radius)
local notation "Ψ" => Pair.jetRead a M ψ


local notation "J" => Jet ℂ n
local notation "Z₀" => moment (U.read M Φ)
local notation "I₀" => density p w U ψ u
variable {ψ u} (hu : Moves a M w ψ u)
    {θ : Vector → Jet ℂ n} (hθ : Principal (V := U.spectrum) (f := U.seed) p w ψ u θ)
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a M ψ))
    {O : Family} (ho : Interior O)

open Network.Flow.Joint.Density.Annulus (Total total total_spec)

theorem moving_front (x : Cloud q) : Continuous (fun y : Vector => front y (region x)) := by
  refine continuous_pi fun i => ?_
  obtain ⟨i,j⟩ := i
  cases i using Fin.cases with
  | zero => exact continuous_apply j
  | succ i => exact continuous_const

variable (ψ u)

include ho in
set_option maxHeartbeats 1200000 in
theorem density_continuous (μ : Dual ℝ J) {y : Vector} (hy : ∀ i, locations O i ≠ y) :
    ContinuousAt (fun z => μ (I₀ O z)) y := by
  have hs : front y (region (locations O)) ∈ separated (O.1+1) := by
    change Function.Injective (Fin.cons y (locations O) : Cloud (O.1+1))
    exact Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => hy i hi,ho.2⟩
  let t := Φ (Short.Cubic.factor M U O)
  let T i : Dual ℝ B := μ.comp ((LinearMap.mulLeft ℝ t).comp
    ((LinearMap.mulLeft ℝ (u i)).comp (Φ).toLinearMap))
  let P i : Fin (O.1+1) → Label s :=
    Fin.cons (Smooth.neutral p w i) (label U.spectrum U.seed ∘ colorAt O)
  have he : (fun z => μ (I₀ O z)) =
      fun z => ∑ i, T i (kernel a M (P i) (front z (region (locations O)))) := by
    funext z
    rw [density,Function.comp_apply,source_read,map_sum,map_sum]
    rfl
  rw [he]
  unfold ContinuousAt
  exact tendsto_finsetSum univ fun i _ =>
    ((Smooth.kernel_smooth a M U.prepared.available (P i) (T i)).continuousOn.continuousAt
      (Smooth.open_separated.mem_nhds hs)).tendsto.comp ((moving_front _).tendsto y)

include ho in
theorem density_total {x : Vector} {lo hi : ℝ}
    (hh : ∀ y, lo ≤ radius (y-x) → radius (y-x) ≤ hi → ∀ i, locations O i ≠ y) :
    Total (band x lo hi) (I₀ O) (total (band x lo hi) (I₀ O)) :=
  total_spec fun μ => band_integrable fun _ hl hr => density_continuous p w U ψ u ho μ (hh _ hl hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
