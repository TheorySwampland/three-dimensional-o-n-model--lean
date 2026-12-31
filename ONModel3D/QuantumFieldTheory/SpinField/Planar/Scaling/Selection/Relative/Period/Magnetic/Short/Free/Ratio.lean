module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Charge

/-! The odd leading term passes to each commensurable sphere ratio by matching powers of the magnetic units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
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

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word


open Network.Flow.Mark (word token view phi)
open Network.Flow.Slot (shrinkBy)
open Spin (Seed label Prepared)
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Signed)

namespace Fields

variable {a} {α : ℝ} (u : Fields a α) {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "χ" => u.charge M
local notation "H" => u.read M φ
local notation "W" => label u.spectrum u.seed


theorem placed_shrink {w : Family} (hw : Plain w) (d : Spacing) :
    placed (0,d) w = shrinkBy d w := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  have hm := hw i
  change Sum.inl (Network.Flow.Mark.placeLeg (0,d) (w.2 i).pin) = (w.2 i).scale d
  cases hi : w.2 i with
  | inl x =>
    change Sum.inl (0 + d.val • x.1,d*x.2.1,x.2.2) = _
    rw [zero_add]
    rfl
  | inr x =>
    rw [hi] at hm
    exact (Nat.succ_ne_zero _ hm).elim

theorem dilation (hs : u.Scales M φ) (d : Spacing) :
    Network.Flow.Mark.Dilates (Network.Flow.Mark.moment H) d (φ (χ d.val⁻¹)) := by
  refine dilates a M φ W χ _ (u.charge_one M) d _ (fun n => ?_) (fun n w hw => ?_)
  · rw [u.charge_pow M _ (inv_pos.mpr d.property),map_pow]
  rw [← placed_shrink hw]
  exact place_value a M φ W χ _ u.prepared.available (u.charge_mul M) hs _ _

theorem leading_base :
    Leading (Network.Flow.Mark.moment H) (radix m) (b^α) (φ (a.eval M u.ratio)) := by
  refine leading a M φ W χ _ (Smooth.base_one v) (u.prepared.leading M u.positive χ
    (u.charge_one M) ?_)
  intro n x hx
  rw [u.charge_mul M _ (pow_pos (inv_pos.mpr (one_pos.trans (Smooth.base_one v))) _) x hx,
    u.charge_pow M _ (inv_pos.mpr (one_pos.trans (Smooth.base_one v))),u.charge_radix]

theorem leading_ratio (hs : u.Scales M φ) (d : Spacing) {l n : ℕ}
    (hl : 0 < l) (hd : d.val^l = b^n) :
    Leading (Network.Flow.Mark.moment H) d (d.val^α) (φ (χ d.val⁻¹)) := by
  refine Network.Flow.Mark.ratio (u.dilation M φ hs d) (u.leading_base M φ) hl hd ?_ ?_
  · rw [← Real.rpow_mul_natCast d.property.le,mul_comm,Real.rpow_natCast_mul d.property.le,hd,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have hd' : (d.val⁻¹)^l = (b⁻¹)^n := by rw [inv_pow,hd,inv_pow]
  rw [← map_pow,← map_pow,← u.charge_radix,
    ← u.charge_pow M _ (inv_pos.mpr d.property),hd',
    u.charge_pow M _ (inv_pos.mpr (one_pos.trans (Smooth.base_one v)))]

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
