module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Value

/-! Every actual reference is eventually positive and contributes one scale factor per magnetic leg. -/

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

include hW hα

theorem reference_positive (d : Spacing) : ∀ᶠ n in atTop, 0 < reference v d n := by
  have hb := Real.rpow_pos_of_pos (zero_lt_one.trans (Smooth.base_one v)) Δ
  have hd := Real.rpow_pos_of_pos d.property Δ
  filter_upwards [(pair_limit h hp W hW hα d).eventually_const_lt
    (inv_pos.mpr (pow_pos hd 2))] with n hn
  exact pos_of_mul_pos_right hn (pow_pos (pow_pos hb 2) _).le

theorem reference_limit (d : Spacing) :
    Tendsto (fun n => ((b^Δ)^n)⁻¹ * (Real.sqrt (reference v d n))⁻¹) atTop (𝓝 (d.val^Δ)) := by
  have hb := Real.rpow_pos_of_pos (zero_lt_one.trans (Smooth.base_one v)) Δ
  have hd := Real.rpow_pos_of_pos d.property Δ
  have ht := (pair_limit h hp W hW hα d).sqrt.inv₀
    (Real.sqrt_pos.mpr (inv_pos.mpr (pow_pos hd 2))).ne'
  rw [Real.sqrt_inv,Real.sqrt_sq hd.le,inv_inv] at ht
  refine ht.congr fun n => ?_
  rw [← pow_mul,mul_comm 2 n,pow_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_pos hb n).le,
    mul_inv]

theorem positive (D : Seed.Stencil q) :
    ∀ᶠ n in atTop, Positive (Seed.mark v) (D.order m n) v.q := by
  filter_upwards [eventually_all.mpr fun i => reference_positive h hp W hW hα (D.d i)] with n hn i
  obtain ⟨k,rfl⟩ := (Survey.place D n m).surjective i
  rw [Survey.get]
  exact hn k

theorem units (D : Seed.Stencil q) :
    Tendsto (fun n => (((b^Δ)^q)^n)⁻¹ * Lag.units (Seed.mark v) (D.order m n) v.q)
      atTop (𝓝 (∏ i, (D.d i).val^Δ)) := by
  refine (tendsto_finsetProd univ fun i _ => reference_limit h hp W hW hα (D.d i)).congr
    fun n => ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← inv_pow,← pow_mul,
    mul_comm n q,pow_mul]
  simp only [inv_pow]
  congr 1
  unfold Lag.units
  refine Fintype.prod_equiv (Survey.place D n m) _ _ fun i => ?_
  rw [Survey.get]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
