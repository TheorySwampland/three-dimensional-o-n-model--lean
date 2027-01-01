module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Slot

/-! Continuity on the separation domain is needed only for a fixed jet order. The magnetic character is a coordinate of the Ward flow. -/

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

open Short (Cloud region)

theorem jetContinuousMul (n : ℕ) : ContinuousMul (Jet ℂ n) := by
  let L : Jet ℂ n →L[ℝ] Jet ℂ n →L[ℝ] Jet ℂ n := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ (Jet ℂ n)))
  exact ⟨(L.continuous.comp continuous_fst).clm_apply continuous_snd⟩

theorem region_continuous (q : ℕ) : Continuous (region (q := q)) :=
  continuous_pi fun i => (continuous_apply i.2).comp (continuous_apply i.1)

theorem kernel_continuous (σ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (h : Available s) (P : Fin q → Label s) (x : Cloud q) (hx : Function.Injective x) :
    ContinuousAt (fun t => Pair.jetRead a M σ (Smooth.kernel a M P (region t))) x := by
  have hy : region x ∈ Smooth.separated q := hx
  have he := (linear_smooth a M h P (Pair.jetRead a M σ).toLinearMap).continuousOn
  exact (he.continuousAt (Smooth.open_separated.mem_nhds hy)).comp
    (region_continuous q).continuousAt

include w in
theorem charge_continuous (σ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    {d : ℝ} (hd : 0 < d) :
    ContinuousAt (fun t => Pair.jetRead a M σ (U.charge M t)) d := by
  let g := Mixed.generator w U.ratio σ
  let c := color r n 0
  let f (t : ℝ) := Real.exp (3*(-Real.log t))
  let h (t : ℝ) := flow g (-Real.log t) c (.inr 0)
  have he (t : ℝ) (ht : 0 < t) :
      (f t)⁻¹ • h t = Pair.jetRead a M σ (U.charge M t) := by
    have hu := congrFun (column_scale (w := w) («φ» := σ) U.prepared (-Real.log t) 0) (.inr 0)
    rw [neg_neg,Real.exp_log ht] at hu
    change h t = (Pi.single (0 : Fin 2) (f t • Pair.jetRead a M σ (U.charge M t)) : Fin 2 → Jet ℂ n) 0 at hu
    rw [hu,Pi.single_eq_same,inv_smul_smul₀ (Real.exp_pos _).ne']
  have hl : ContinuousAt (fun t => -Real.log t) d := (Real.continuousAt_log hd.ne').neg
  have hf : ContinuousAt f d := Real.continuous_exp.continuousAt.comp
    (show ContinuousAt (fun t => 3*(-Real.log t)) d from continuousAt_const.mul hl)
  have hh : ContinuousAt h d := (continuous_apply (Sum.inr (0:Fin 2))).continuousAt.comp
    ((Ward.flow_vector g _ c).continuousAt.comp hl)
  exact ((hf.inv₀ (Real.exp_pos _).ne').smul hh).congr
    ((eventually_gt_nhds hd).mono fun t ht => he t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
