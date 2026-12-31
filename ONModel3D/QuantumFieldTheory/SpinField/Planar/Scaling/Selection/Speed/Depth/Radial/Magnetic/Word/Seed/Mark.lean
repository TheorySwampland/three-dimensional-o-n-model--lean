module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Letter

/-! The normalized mark on an arbitrary finite measurement region
is the unprojected stationary magnetic reading of the same word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions kernel batch)
open Product (indices groupedSeries joint)
open Letter.Period.Magnetic.Short (Scaled Advances Cloud snap region)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances other_zero coord rotate_coord column_label)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open scoped Classical Topology


open MeasureTheory Recovery.Letter Meet.Reading
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Meet.Restart.Layer (shiftMap shiftMap_apply shift_preserves translate_ae)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {φ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits φ)
    (hp : 0 < entry v.system v.W 0 0)

def mark (v : Model Q Δ m (A × Tag.Bits)) (c : Fin 2) (x : A × Tag.Bits) : ℝ :=
  (entry v.system v.W 0 0)⁻¹ * Tag.mark c x

theorem shifted (c : Fin 2) (y : Site) :
    ⇑(shiftMap v.fixed v.homogeneous y ((physical v h hp).test c)).val =ᵐ[v.q.toMeasure]
      fun ω => mark v c (ω y) := by
  rw [shiftMap_apply]
  refine (translate_ae v.homogeneous y _).trans ?_
  have he := (Lp.coeFn_smul (entry v.system v.W 0 0)⁻¹ (touch v c).val)
  refine ((shift_preserves v.homogeneous y).quasiMeasurePreserving.ae_eq_comp he).trans ?_
  filter_upwards [(shift_preserves v.homogeneous y).quasiMeasurePreserving.ae_eq_comp
    (Meet.Terminal.evaluate_word v.q (box 0) (tag c))] with ω hω
  change (entry v.system v.W 0 0)⁻¹ * ((Hilbert.tests v.q).expand (box 0) (tag c)) (Reference.shift y ω) = _
  simp only [Function.comp_apply] at hω
  rw [hω]
  change (entry v.system v.W 0 0)⁻¹ * Tag.mark c (ω (y+0)) = _
  rw [add_zero]
  rfl

theorem raw {S : Finset Site} (c : Fin q → Fin 2) (y : Fin q → Site)
    (f : (↥S → A × Tag.Bits) → ℝ)
    (hf : ∀ ω : Site → A × Tag.Bits, f (S.restrict ω) = ∏ i, mark v (c i) (ω (y i))) :
    Profile.scalar (source a) f = actual a (physical v h hp) c y := by
  apply ordinary
  filter_upwards [ae_all_iff.mpr fun i => shifted h hp (c i) (y i)] with ω hω
  rw [hf]
  exact Finset.prod_congr rfl fun i _ => (hω i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
