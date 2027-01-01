module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.All
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Regularity and the exact scaling law of the angular principal follow from a single nonzero physical pair. -/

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

open Smooth (neutral outputKernel)
open Band (EnergyIndex)
variable (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (hp : Prepared a V f t α)


variable {ψ u} {θ : Vector → Jet ℂ n} (hθ : Principal (V := V) (f := f) p w ψ u θ)
open UniqueCFT.Rigidity.Ward (Expands flow pair_dilation triple_dilation)
local notation "φ" => lower a M ψ
local notation "D" => generator w t φ

open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Short (region)

variable (U : Fields a α)

theorem unit_nonzero (M : ℕ) :
    Nonzero a M U.spectrum U.seed (Pi.single 0 1) := by
  have hr : pairAt (Pi.single 0 1) = region unitPair := by
    funext i
    obtain ⟨j,l⟩ := i
    fin_cases j <;> rfl
  rw [Nonzero,hr]
  intro he
  have ht := congrArg (UniqueCFT.Rigidity.Arc.QuotientRing.residue a.drift M a.experiment.zero)
    (U.norm_pair M)
  rw [map_mul,he,mul_zero,map_one] at ht
  exact zero_ne_one ht

variable (hP : Principal (V := U.spectrum) (f := U.seed) p w ψ u θ)

include hP

set_option maxHeartbeats 900000 in
theorem principal_continuous : ContinuousOn θ {z | z ≠ 0} := by
  let y : Fin 2 → Jet ℂ n := Pi.single 0 1
  let c := spin r n y
  let x := pairAt (Pi.single 0 1)
  let A := labels p w (label U.spectrum U.seed)
  let f₀ := readBand ψ A U.spectrum ![c,c] 0 Δ y (Axis.resonance v 3) x
  have he : IsUnit (mixed a M A φ 2 x ![c,c]) :=
    pair_unit p w φ (unit_nonzero U M)
  let h := times (↑(he.unit⁻¹) : Jet ℂ n)
  have ht := spin_continuous (ψ := ψ) (w := w) (u := u) p U.spectrum U.seed
    U.prepared.available U.spectrum
  refine (h.continuous.comp_continuousOn (f₀.continuous.comp_continuousOn ht)).congr ?_
  intro z hz
  symm
  change h (f₀ _) = _
  unfold f₀ A c x
  rw [value_at p w U.prepared hP U.spectrum (pair_region tip_ne) _ 0 y rfl hz]
  change (↑(he.unit⁻¹) : Jet ℂ n) * (θ z * ↑he.unit) = _
  rw [mul_left_comm,Units.inv_mul,mul_one]

theorem principal_homogeneous (hu : Moves a M w ψ u)
    (hl : Laws p w U.spectrum U.seed U.ratio φ) :
    ∀ r₀ : ℝ, 0 < r₀ → ∀ z ≠ 0, r₀^3 • θ (r₀ • z) = θ z := by
  intro r₀ hr z hz
  have h := principal_scale p w U.prepared hP hu (more p w hl 0) (hl 0) tip_ne
    (Pi.single 0 1) (spin r n (Pi.single 0 1)) (pair_unit p w φ (unit_nonzero U M))
    (Real.log r₀) hz
  have hx : Real.exp (3 * Real.log r₀) = r₀ ^ 3 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hr] using Real.exp_natCast_mul 3 (Real.log r₀)
  rwa [hx,Real.exp_log hr] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
