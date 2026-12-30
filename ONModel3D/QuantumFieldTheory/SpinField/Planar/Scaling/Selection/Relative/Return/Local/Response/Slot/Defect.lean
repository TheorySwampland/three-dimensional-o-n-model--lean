module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Map

/-! Replace the insertion around one mark by its output bands. The error decays in
the ratio of the cutoff radius to the distance of the marks, uniformly in the
depth of the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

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

open UniqueCFT.Rigidity.Profile (Vector Cutoff site)
open Letter.Period (seriesPartial)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Family columnLabel insertion insertionInput)

variable {a M} {n q : ℕ} {T : ℝ} {w : Letter.Period.Neutral s}

/-- The reading of a slot minus its expansion over the output bands. -/
def slotDefect (V : Spectrum s T) (P : Fin (q+1) → Label s) (l : Fin (q+1)) (N : ℕ)
    (Y : Fin (q+1) → Site) (L : Dual ℝ B) (x : Test) : ℝ :=
  L (a.eval M (slotMap P l N Y x)) - L (Family.slotSum a M V P l N x Y)

def bandValue (V : Spectrum s T) (P : Fin (q+1) → Label s) (l : Fin (q+1)) (N : ℕ)
    (Y : Fin (q+1) → Site) (e : ℝ) (j : Band.EnergyIndex v T e) : B :=
  Product.joint a M (Smooth.batch (Function.update P l (columnLabel V e j)) N) Y

private theorem slot_sum_read (V : Spectrum s T) (P : Fin (q+1) → Label s) (l : Fin (q+1)) (N : ℕ)
    (Y : Fin (q+1) → Site) (L : Dual ℝ B) (x : Test) : L (Family.slotSum a M V P l N x Y) =
      ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
        L.comp (LinearMap.mulRight ℝ (bandValue (a := a) (M := M) V P l N Y e j))
          (a.eval M (rowAt V j N x)) := by
  rw [Family.slotSum,map_sum]
  exact sum_congr rfl fun e _ => map_sum L _ _

theorem Balanced.mul_right {L : Fin r → Dual ℝ B} (hL : Balanced a M w L) (x : B) :
    Balanced a M w fun i => (L i).comp (LinearMap.mulRight ℝ x) := by
  intro k y
  simpa only [LinearMap.comp_apply,LinearMap.mulRight_apply,mul_assoc] using hL k (y*x)

private theorem insertion_defect {L : Fin r → Dual ℝ B} (hL : Balanced a M w L) (V : Spectrum s T)
    (P : Fin (q+1) → Label s) (l : Fin (q+1)) (N : ℕ) (Y : Fin (q+1) → Site) (y : Site) :
    ∑ i, slotDefect V P l N Y (L i) (blend ((P l).input N) (linear (S y) (insertionInput w N i))) =
      (b^3)^N * ∑ i, slotDefect V P l N Y (L i) (blend ((P l).input N) (linear (S y) (w.centered i))) := by
  have h (H : Test →ₗ[R] R) {L : Fin r → Dual ℝ B} (hL : Balanced a M w L) :
      ∑ i, L i (a.eval M (H (blend ((P l).input N) (linear (S y) (insertionInput w N i))))) =
        (b^3)^N * ∑ i, L i (a.eval M (H (blend ((P l).input N) (linear (S y) (w.centered i))))) :=
    balanced_insertion hL N (H.comp ((Pair.multiplySeries ((P l).input N)).comp (linear (S y))))
  simp only [slotDefect,slot_sum_read,sum_sub_distrib,mul_sub]
  rw [h _ hL]
  congr 1
  rw [sum_comm,sum_comm (s := univ) (t := Band.levels v T),mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm,mul_sum]
  exact sum_congr rfl fun j _ => h _ (hL.mul_right _)

private theorem near_box (L : Fin r → Dual ℝ B) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) (k Z : ℕ)
    (hZ : ρ ≤ Z) (H : Test →ₗ[R] R) (x : Test) : near a M w L χ k H x =
      ∑ y ∈ box (Z*(width m)^k), χ (site (width m) k y) * inserted a M L H x w.centered y +
        markReading a M L H x := by
  rw [near,tsum_eq_sum fun y hy => ?_]
  rw [cutoff_outside hχ,zero_mul]
  refine lt_of_le_of_lt ?_ (not_le.mp (mt mem_box_norm.mpr hy))
  push_cast
  exact mul_le_mul_of_nonneg_right hZ (by positivity)

private theorem defect_split (L : Fin r → Dual ℝ B) (V : Spectrum s T) (P : Fin (q+1) → Label s)
    (l : Fin (q+1)) (N : ℕ) (Y : Fin (q+1) → Site) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (k Z : ℕ) (hZ : ρ ≤ Z) (x : Test) :
    near a M w L χ k (slotMap P l N Y) x - ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
      near a M w (fun i => (L i).comp (LinearMap.mulRight ℝ (bandValue (a := a) (M := M) V P l N Y e j)))
        χ k (rowAt V j N) x =
    ∑ y ∈ box (Z*(width m)^k), χ (site (width m) k y) *
        ∑ i, slotDefect V P l N Y (L i) (blend x (linear (S y) (w.centered i))) +
      ∑ i, slotDefect V P l N Y (L i) (seriesPartial i x) := by
  simp only [near_box _ hχ k Z hZ,slotDefect,slot_sum_read,sum_sub_distrib,mul_sub,sum_add_distrib]
  have h₁ : ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e, ∑ y ∈ box (Z*(width m)^k),
      χ (site (width m) k y) * inserted a M (fun i => (L i).comp
        (LinearMap.mulRight ℝ (bandValue (a := a) (M := M) V P l N Y e j))) (rowAt V j N) x w.centered y =
      ∑ y ∈ box (Z*(width m)^k), χ (site (width m) k y) * ∑ i, ∑ e ∈ Band.levels v T,
        ∑ j : Band.EnergyIndex v T e, (L i).comp
          (LinearMap.mulRight ℝ (bandValue (a := a) (M := M) V P l N Y e j))
            (a.eval M (rowAt V j N (blend x (linear (S y) (w.centered i))))) := by
    simp only [inserted,mul_sum]
    rw [sum_congr rfl fun e _ => sum_comm,sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun e _ => sum_comm,sum_comm]
  have h₂ : ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e, markReading a M (fun i => (L i).comp
        (LinearMap.mulRight ℝ (bandValue (a := a) (M := M) V P l N Y e j))) (rowAt V j N) x =
      ∑ i, ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e, (L i).comp
          (LinearMap.mulRight ℝ (bandValue (a := a) (M := M) V P l N Y e j))
            (a.eval M (rowAt V j N (seriesPartial i x))) := by
    simp only [markReading]
    rw [sum_congr rfl fun e _ => sum_comm,sum_comm]
  rw [h₁,h₂]
  simp only [inserted,markReading]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
