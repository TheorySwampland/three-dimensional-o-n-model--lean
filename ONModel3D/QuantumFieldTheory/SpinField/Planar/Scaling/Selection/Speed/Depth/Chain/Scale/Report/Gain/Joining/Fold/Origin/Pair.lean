module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Limit

/-! The two-point references at every fixed positive spacing converge with their true normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Critical Reference Finset Filter MeasureTheory
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (shiftMap shiftMap_zero)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short (Cloud snap origin snap_origin region)
open Selection.Return.Local
open LocalTest (regular)
open Smooth (sites)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Chain.Scale.Report.Gain.Carrier.Contact (model_positive)
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Recovery.Letter
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ψ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits ψ)
    (hp : 0 < entry v.system v.W 0 0)

local notation "b" => (width m:ℝ)
local notation "u" => (b^(3:ℝ) * (b^Δ)^q)

set_option maxHeartbeats 1200000

open Letter.Period.Magnetic.Short.Free (Fields)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Letter.Period.Magnetic.Short.Spin (label)
open Smooth (kernel)
open Meet.Mixing (mean)

variable {α : ℝ} (W : Fields a α) (hW : W.seed = Seed.physical v h hp) (hα : Δ < α)

local notation "ρ" => residue a.drift 0 a.experiment.zero

def reference (v : Model Q Δ m (A × Tag.Bits)) (d : Spacing) (n : ℕ) :=
  mean v.q (Lag.pairSites ⌊b^n*d.val⌋₊) (Lag.pairTest (Seed.mark v) ⌊b^n*d.val⌋₊)

theorem normalized (d : Spacing) :
    ρ (kernel a 0 (label W.spectrum W.seed ∘ fun _ : Fin 2 => 0)
      (region (d.val • Survey.line))) = ((d.val^Δ)^2)⁻¹ := by
  have h₁ := W.ordinary 0 2 (fun _ => 0) Survey.line Survey.distinct d
  have h₂ : a.eval 0 W.pair =
      kernel a 0 (label W.spectrum W.seed ∘ fun _ : Fin 2 => 0) (region Survey.line) :=
    W.reference 0
  rw [W.charge_at,← h₂,Pair.residue_eval,W.one] at h₁
  have hh := congrArg (((d.val^Δ)^2)⁻¹ * ·) h₁
  rwa [inv_mul_cancel_left₀ (pow_ne_zero 2 (Real.rpow_pos_of_pos d.property Δ).ne'),mul_one] at hh

include hW hα in
theorem pair_limit (d : Spacing) :
    Tendsto (fun n => ((b^Δ)^2)^n * reference v d n) atTop (𝓝 (((d.val^Δ)^2)⁻¹)) := by
  have hx : Function.Injective (d.val • Survey.line) :=
    fun _ _ he => Survey.distinct (smul_right_injective _ d.property.ne' he)
  have ht := Seed.magnetic 0 W.prepared hα hx (fun _ => 0) (ρ).toLinearMap
  rw [← normalized W d]
  refine ht.congr fun n => ?_
  rw [AlgHom.toLinearMap_apply]
  have hb := zero_lt_one.trans (Smooth.base_one v)
  rw [map_mul,map_pow,map_pow,Pair.residue_eval,MvPowerSeries.constantCoeff_inv,W.prepared.base,
    Real.rpow_neg hb.le,inv_inv,Response.joint_residue,hW,reference,← pair h hp]
  simp only [Reference.Action.Series.initial]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
