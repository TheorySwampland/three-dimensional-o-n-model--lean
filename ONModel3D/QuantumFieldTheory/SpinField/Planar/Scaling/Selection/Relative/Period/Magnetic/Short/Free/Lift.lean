module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Plain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

/-! One formal moment functional for every order, obtained by choosing one series per multiset of legs. -/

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


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read residue residue_read)
open Network.Flow.Mark (word)
open Network.Flow.Mark.Source (list list_word)

variable (W : Fin 2 → Label s) (t : ℝ → MvPowerSeries (Fin r) ℝ) (z : MvPowerSeries (Fin r) ℝ)

def Lift (L : Space R →ₗ[R] R) : Prop :=
  ∀ M w, read a.drift M (Network.Flow.Mark.moment L w) =
    value a M (AlgHom.id ℝ _) W (a.eval M ∘ t) (a.eval M z) w

theorem series (h : Available s) (w : Family) :
    ∃ y : R, ∀ M, read a.drift M y =
      value a M (AlgHom.id ℝ _) W (a.eval M ∘ t) (a.eval M z) w := by
  by_cases hw : Function.Injective (locations w)
  · obtain ⟨u,hu⟩ := kernel_series a h (tags W w) hw
    refine ⟨subst a.inverse (z^w.1 * (units t w * u)),fun M => ?_⟩
    rw [← Letter.Period.atRoot_apply a.centered,value,ite_eq_left hw,moment]
    change a.eval M _ = _ * (units _ w * _)
    simp only [map_mul,map_pow,units,map_prod,Function.comp_apply,hu]
  exact ⟨0,fun M => by rw [value,ite_eq_right hw,map_zero]⟩

theorem list_pins (J : Type) [CommRing J] (w : Family) :
    word J (list id (pins w)) = word J w := by
  rw [list_word,Cut.Free.product,Multiset.map_id]
  exact (Cut.Free.product J (fun i => (w.2 i).pin) univ.val).symm

theorem exists_lift (h : Available s) : ∃ L, Lift a W t z L := by
  choose Y hY using fun m : Multiset Leg => series a W t z h (list id m)
  refine ⟨Cut.Free.functional Y,fun M w => ?_⟩
  rw [Network.Flow.Mark.moment,Network.Flow.Mark.word,Cut.Free.functional_finset]
  refine (hY (pins w) M).trans ?_
  rw [← functional_word,← functional_word,Network.Flow.Mark.moment,Network.Flow.Mark.moment,list_pins]

variable {a W t z} {L : Space (MvPowerSeries (Fin r) ℝ) →ₗ[MvPowerSeries (Fin r) ℝ] MvPowerSeries (Fin r) ℝ}

theorem Lift.project (h : Lift a W t z L) {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : B →ₐ[ℝ] J) (w : Family) :
    φ (read a.drift M (Network.Flow.Mark.moment L w)) =
      value a M φ W (a.eval M ∘ t) (φ (a.eval M z)) w := by
  rw [h M w,value,value]
  split
  · rw [map_mul,map_pow]
    rfl
  rw [map_zero]

theorem Lift.constant (h : Lift a W t z L) (M : ℕ) (w : Family) :
    constantCoeff (Network.Flow.Mark.moment L w) =
      value a M (residue a.drift M a.experiment.zero) W (a.eval M ∘ t)
        (residue a.drift M a.experiment.zero (a.eval M z)) w := by
  rw [← h.project M (residue a.drift M a.experiment.zero),residue_read]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
