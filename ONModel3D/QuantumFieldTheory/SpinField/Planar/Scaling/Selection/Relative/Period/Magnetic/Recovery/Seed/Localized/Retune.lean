module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Cloud
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A free exterior word may be measured with an arbitrarily small common unit. Only a scalar changes, independently of the entire interior state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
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

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


open Letter.Period.Magnetic.Short (Cloud region origin snap)
open Product (joint)
open Smooth (Available Label batch sites kernel)
open Selection.Return.Local.Response (Settles)
open Letter.Packet.Field.Low (Outer)
local notation "b" => (width m : ℝ)
variable {a M} {q : ℕ} {V : Spectrum s 3} {x : Cloud q}
    {he : Outer v} {z : Level s he 3} (p : Projection z)

open Network.Flow (Family)
open Network.Flow.Mark (view view_word word Space)
open Speed.Depth.Radial.Magnetic.Word
open Letter.Period.Magnetic.Short (units locations moment_join)
open Letter.Period.Magnetic.Short.Free (Fields functional_word join_location)
open Critical (Spacing)

variable {J : Type} [CommRing J] [Algebra ℝ J] {α : ℝ}
    (U : Fields a α) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)
local notation "H" => U.read M φ
local notation "χ" => U.charge M

theorem retune (O : Family) (d : Spacing) :
    view H O = φ (units χ O * χ d.val⁻¹ ^ O.1) •
      view H (exteriorWord (locations O) (fun i => (O.2 i).pin.2.2) d) := by
  let E := exteriorWord (locations O) (fun i => (O.2 i).pin.2.2) d
  have he : units χ E = χ d.val ^ O.1 := by
    change (∏ _ : Fin O.1, χ d.val) = _
    rw [prod_const,card_univ,Fintype.card_fin]
  have hr (w : Family) : view H O (word J w) =
      φ (units χ O * χ d.val⁻¹ ^ O.1) * view H E (word J w) := by
    rw [view_word,view_word,Fields.read,functional_word,functional_word,
      Short.Free.value,Short.Free.value,join_location,join_location]
    have hl : locations E = locations O := rfl
    split
    · rename_i hi
      split
      case isFalse hn => exact (hn hi).elim
      rw [moment_join,moment_join,he,hl]
      have ht : Short.tags (Short.Spin.label U.spectrum U.seed) E =
          Short.tags (Short.Spin.label U.spectrum U.seed) O := rfl
      rw [ht,mul_left_comm (φ (units χ O * χ d.val⁻¹ ^ O.1)),← map_mul]
      refine congrArg (fun u => (φ (U.norm M))^(O.1+w.1) * φ u) ?_
      rw [← mul_assoc (units χ O * _),← mul_assoc (units χ O * _),
        mul_assoc (units χ O) _ (χ d.val ^ O.1),← mul_pow,U.charge_inv M d.val d.property,
        one_pow,mul_one]
      rfl
    rename_i hn
    split
    · next hi => exact (hn hi).elim
    rw [mul_zero]
  apply LinearMap.ext
  intro z
  rw [LinearMap.smul_apply,smul_eq_mul]
  change view H O z = _ * view H E z
  induction z using AddMonoidAlgebra.induction_on with
  | of m =>
    have hh : word J (Network.Flow.Mark.Source.list id m) =
        AddMonoidAlgebra.single m (1 : J) := by
      rw [Network.Flow.Mark.Source.list_word,Cut.Free.product,Multiset.map_id]
    have hr' := hr (Network.Flow.Mark.Source.list id m)
    rw [hh] at hr'
    exact hr'
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,mul_add]
  | smul _ _ hx => rw [map_smul,map_smul,hx,mul_smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
