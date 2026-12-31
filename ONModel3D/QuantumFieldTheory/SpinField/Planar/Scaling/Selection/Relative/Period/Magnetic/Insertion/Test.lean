module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Arc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! All subtracted pairs reduce to the same unit-distance test by the exact mixed dilation law. -/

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

open Letter.Period.Magnetic.Short (Cloud region)
open Letter.Period.Magnetic.Short.Free (Fields)
open QFTInfra.Foundation (radius)
open Smooth (positions)
open MeasureTheory

theorem avoids {x : Region q} (hx : x ∈ separated q) {y : Vector} {t : ℝ}
    (ht : 0 < t) {d : Fin q → ℝ} (hd : ∀ i, 0 < d i)
    (hy : ∀ i, t * d i < radius (y - positions x i)) :
    front y x ∈ separated (q+1) := by
  have h₀ (i) : y ≠ positions x i := by
    intro he
    have h := hy i
    rw [he,sub_self,show radius (0 : Vector) = 0 by simp [QFTInfra.Foundation.radius]] at h
    exact (mul_pos ht (hd i)).not_gt h
  change Function.Injective (Fin.cons y (positions x) : Fin (q+1) → Vector)
  exact Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => h₀ j hj.symm,hx⟩

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)
local notation "Φ" => Pair.jetRead a M (lower a M ψ)

def pairTest (ε : ℝ) :=
  ∫ z, hard unitPair (fun _ => 1) ε (times (Φ (U.norm M)^2) ∘
    source p w U.spectrum U.seed ψ u (region unitPair) (fun _ => 0)) z

variable {ψ u} (hu : Moves a M w ψ u)
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a M ψ))
include hu hl
set_option maxHeartbeats 700000 in
theorem reduce_pair (d : Spacing) {ε : ℝ} (hε : 0 < ε) :
    (∫ z, hard (positions (testPair d)) (fun _ => d.val) ε
      (times (Jet.project n (unit U ψ d)^2) ∘
        source p w U.spectrum U.seed ψ u (testPair d) (fun _ => 0)) z) = pairTest p w U ψ u ε := by
  have he (z : Vector) : (∀ i, ε * d.val < radius (d.val • z - positions (testPair d) i)) ↔
      (∀ i, ε * 1 < radius (z - unitPair i)) := by
    refine forall_congr' fun i => ?_
    change ε * d.val < radius (d.val • z - d.val • unitPair i) ↔ _
    rw [← smul_sub,Stress.Geometry.radius_smul d.property.le,mul_comm ε d.val,
      mul_lt_mul_iff_right₀ d.property,mul_one]
  rw [Ward.integral_shift_scale _ 0 d.property,← integral_smul,pairTest]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [zero_add,hard,he,Function.comp_apply]
  split
  · rename_i hz
    have hx := avoids (x := region unitPair) unitPair_injective hε
      (d := fun _ => 1) (fun _ => one_pos) (y := z) hz
    have ht := scaled_at (q := 1) p w U hu hl hx (fun _ => 0) d
    rw [evaluated,map_mul,mul_pow]
    change d.val^3 • (Φ (U.norm M)^2 * Φ (U.charge M d.val)^2 *
      source p w U.spectrum U.seed ψ u (d.val • region unitPair) (fun _ => 0) (d.val • z)) =
      Φ (U.norm M)^2 * source p w U.spectrum U.seed ψ u (region unitPair) (fun _ => 0) z
    rw [mul_assoc,← mul_smul_comm,ht]
  exact smul_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
