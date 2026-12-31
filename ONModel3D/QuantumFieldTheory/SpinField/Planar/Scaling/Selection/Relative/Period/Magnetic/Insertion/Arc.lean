module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Sharp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A hard spherical hole at each magnetic leg gives the derivative of its normalized word. Each subtraction uses a reference pair at exactly that leg unit. -/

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

open Letter.Period.Magnetic.Short.Free (Fields)
open Critical (Spacing)
open Smooth (positions)
variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)

def Result (x : Region q) (k : Fin q → Fin 2) (d : Fin q → Spacing) : Prop :=
  let Z := unit U ψ ∘ d
  let P := ∏ i, Jet.project n (Z i)
  let L := halveBy (P * Jet.project n (ordinary U ψ x k))
  let y := fun i => testPair (d i)
  Tendsto (spherical L (positions x) (fun i => positions (y i)) (fun i => (d i).val)
    (times P ∘ source p w U.spectrum U.seed ψ u x k)
    (fun i => times (Jet.project n (Z i)^2) ∘
      source p w U.spectrum U.seed ψ u (y i) (fun _ => 0)))
      (𝓝[>] 0) (𝓝 (Jet.dot n ((∏ i, Z i) * ordinary U ψ x k)))

variable {ψ u}

set_option maxHeartbeats 1200000 in
theorem result (hd : Δ < 1) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hf : g ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g)
    (hn : n+1 ≤ M) (hu : Moves a M w ψ u)
    {x : Region (q+2)} (hx : x ∈ separated (q+2))
    (k : Fin (q+2) → Fin 2) (d : Fin (q+2) → Spacing) :
    Result p w U ψ u x k d := by
  have ht := U.prepared
  have hφ := arc_laws ht p w U.positive.le hd hν hS hf hQ n (by omega) (lower a M ψ)
  have hp : Nonzero a M U.spectrum U.seed (Pi.single 0 1) := by
    have hr : pairAt (Pi.single 0 1) = Short.region unitPair := by
      funext i
      obtain ⟨j,l⟩ := i
      fin_cases j <;> rfl
    rw [Nonzero,hr,unit_residue ht M U.joint U.positive.le]
    exact one_ne_zero
  obtain ⟨C,hC⟩ := finite p w ht hd hν hS hf hQ tip_ne hp hu hn hφ
  obtain ⟨θ,hθ⟩ := principal p w ψ u ht
  have hb := Smooth.base_one v
  refine sharp (θ := θ) (r := b⁻¹) (C := C) (X := fun i => ordinary U ψ
      (testPair (d i)) (fun _ => 0)) (K := ordinary U ψ x k)
    (Z := unit U ψ ∘ d) ⟨inv_pos.mpr (one_pos.trans hb),inv_lt_one_of_one_lt₀ hb⟩
    (admissible p w ht hu hθ hφ hx k _ (fun i => (d i).property))
    (fun i => admissible p w ht hu hθ hφ (testPair_separated (d i)) _ _
      (fun _ => (d i).property)) (hC q x hx k) (fun i => normalized U ψ hn (d i)) ?_
  exact fun i => hC 0 _ (testPair_separated (d i)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
