module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Scale

/-! Transport the neutral velocity and the magnetic columns by independent logarithmic scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal

open Selection.Letter.Period.Magnetic Selection.Letter.Period.Magnetic.Insertion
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


open UniqueCFT UniqueCFT.Rigidity
open Smooth (positions)
open Ward (flow flow_fixed dilation_scale)
open Letter.Period.Magnetic.Short.Free (Fields)
variable (U : Fields a α) {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n}

local notation "W" => labels p w (label U.spectrum U.seed)
local notation "φ" => Selection.Return.Local.Response.lower a M ψ
local notation "Φ" => Pair.jetRead a M φ

theorem column_product (x : Region q) (k : Fin q → Fin 2) (y : Vector) (c : Fin q → Jet ℂ n) :
    mixed a M W φ (q+1) (front y x)
      (Fin.cons (pad r n u) (fun i => spin r n (Pi.single (k i) (c i)))) =
      (∏ i, c i) * source p w U.spectrum U.seed ψ u x k y := by
  let l (i : Fin q) : Fin r ⊕ Fin 2 := .inr (k i)
  rw [← incoming_extend,Mixed.sum_insert p W (fun _ => rfl),source_read,
    sum_eq_single_of_mem l (mem_univ _)]
  · have h (i : Fin q) : spin r n (Pi.single (k i) (c i)) (l i) = c i :=
      Pi.single_eq_same _ _
    simp only [h,mul_sum,mul_assoc]
    rfl
  intro j _ hj
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
  have hz : spin r n (Pi.single (k i) (c i)) (j i) = 0 := by
    cases he : j i with
    | inl l => rfl
    | inr v => exact Pi.single_eq_of_ne (show v ≠ k i from fun h => hi (he.trans (congrArg Sum.inr h))) _
  rw [prod_eq_zero (mem_univ i) hz]
  simp

theorem moved_front (x : Region q) (y b : Vector) :
    moved (front y x) b = front (specialMap b y) (moved x b) := by
  funext j
  obtain ⟨i,k⟩ := j
  exact Fin.cases rfl (fun _ => rfl) i

theorem slot_flow (hu : Moves a M w ψ u) (x : Region q) (k : Fin q → Fin 2) (y b : Vector) :
    evolved (front y x) (Mixed.generator w U.ratio φ)
      (Fin.cons (pad r n u) (fun i => color r n (k i))) b =
      Fin.cons (pad r n u) (fun i => spin r n (Pi.single (k i)
        (let l := Real.log (specialDenom b (positions x i))
         Real.exp (3*l) • Φ (U.charge M (Real.exp (-l)))))) := by
  have hv : Mixed.generator w U.ratio φ (pad r n u) = 0 := by
    rw [Mixed.generator,both_pad,velocity_rate hu,map_zero]
  funext i
  exact Fin.cases (flow_fixed hv (Real.log (specialDenom b y))) (fun i =>
    column_scale (w := w) («φ» := φ) U.prepared
      (Real.log (specialDenom b (positions x i))) (k i)) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
