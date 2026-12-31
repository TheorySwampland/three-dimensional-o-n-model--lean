module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Neutral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! An additional inserted leg is precisely the centered three-energy row of the translated exterior word. -/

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

open Letter.Period.Magnetic.Short (Cloud region origin tags locations)
open Letter.Period.Magnetic.Short.Free (Fields)
open Smooth (kernel neutral positions)

variable (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (V f)
local notation "Φ" => Pair.jetRead a M (lower a M ψ)

theorem source_read (x : Region q) (k : Fin q → Fin 2) (y : Vector) :
    source p w V f ψ u x k y = ∑ j, u j *
      Φ (kernel a M (Fin.cons (Smooth.neutral p w j) (label V f ∘ k) : Fin (q+1) → Label s)
        (front y x)) := by
  let l (i : Fin q) : Fin r ⊕ Fin 2 := .inr (k i)
  rw [source,Mixed.sum_insert p Y (fun _ => rfl),sum_eq_single_of_mem l (mem_univ _)]
  · have h (i : Fin q) : color r n (k i) (l i) = 1 := Pi.single_eq_same _ _
    simp only [h,prod_const_one,one_mul]
    rfl
  intro j _ hj
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
  have hz : color r n (k i) (j i) = 0 := by
    cases he : j i with
    | inl l => rfl
    | inr v => exact Pi.single_eq_of_ne (show v ≠ k i from fun h => hi (he.trans (congrArg Sum.inr h))) _
  rw [prod_eq_zero (mem_univ i) hz]
  simp

variable (U : Fields a α)

theorem source_zero {x : Cloud q} (hx : Function.Injective (origin x)) (k : Fin q → Fin 2) :
    source p w U.spectrum U.seed ψ u (region x) k 0 =
      ∑ j, u j * ∑ i : Band.EnergyIndex v 3 3,
        Φ (U.spectrum.entry a M i (w.centered j)) *
        Φ (kernel a M (Short.outer U.spectrum (label U.spectrum U.seed ∘ k) 3 i)
          (region (origin x))) := by
  rw [source_read]
  refine sum_congr rfl fun j _ => congrArg (u j * ·) ?_
  change Φ (kernel a M (Fin.cons (Smooth.neutral p w j) (label U.spectrum U.seed ∘ k) :
    Fin (q+1) → Label s) (region (origin x))) = _
  rw [Short.head_change a M U.spectrum _ U.prepared.available hx _ (show (3:ℝ) ≤ 3 from le_rfl),map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul]
  exact congrArg (fun x => Φ x * _) (Smooth.neutral_entry a M p w U.prepared.available U.spectrum i j)

open Letter.Period.Magnetic.Short (Cubic.row Cubic.embedding Cubic.factor)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior)
open scoped Matrix

theorem source_row {O : Family} (ho : Exterior O) :
    times (Φ (Short.Cubic.factor M U O))
      (source p w U.spectrum U.seed ψ u (region (locations O)) (fun i => (O.2 i).pin.2.2) 0) =
    Short.Cubic.row M U Φ O ⬝ᵥ (Short.Cubic.embedding M U Φ w *ᵥ u) := by
  have hx : Function.Injective (origin (locations O)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => ho.2.2 j hj,ho.2.1⟩
  rw [source_zero p w ψ u U hx]
  change Φ _ * _ = _
  simp only [dotProduct,Short.Cubic.row,Short.Cubic.embedding,Matrix.mulVec,Matrix.of_apply,
    map_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show label U.spectrum U.seed ∘ (fun i => (O.2 i).pin.2.2) =
      tags (label U.spectrum U.seed) O from rfl]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
