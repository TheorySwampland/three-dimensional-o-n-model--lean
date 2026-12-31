module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Color

/-! Internal signed permutations preserve the magnetic moment
after multiplying by the signs of all letters. -/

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

variable {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)
    (W : Fin 2 → Label s) (χ : ℝ → QuotientRing (Fin r) a.drift M) (c : J)

open Recovery.Letter.Restart.Symmetry (Signed)
open Spin (Seed label turn_input rotate_signed)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)

variable (V : Spectrum s 3) (p : Seed v)

def permute (g : Signed (Fin 2)) (w : Family) : Family :=
  ⟨w.1,fun i => .inl ((w.2 i).pin.1,(w.2 i).pin.2.1,g.perm (w.2 i).pin.2.2)⟩

def factor (J : Type) [CommRing J] [Algebra ℝ J] (g : Signed (Fin 2)) (w : Family) :=
  ∏ i, algebraMap ℝ J (g.sign (w.2 i).pin.2.2)

theorem same_position (g : Signed (Fin 2)) (w : Family) :
    locations (permute g w) = locations w := by
  funext i
  change (w.2 i).pin.1 = (w.2 i).center
  cases w.2 i <;> rfl

theorem same_unit (g : Signed (Fin 2)) (w : Family) :
    units χ (permute g w) = units χ w := by
  change (∏ i, χ (w.2 i).pin.2.1.val) = (∏ i, χ (w.2 i).first)
  exact prod_congr rfl fun i _ => by cases w.2 i <;> rfl

theorem factor_map (g : Signed (Fin 2)) (w : Family) : φ (factor B g w) = factor J g w := by
  simp only [factor,map_prod,AlgHom.commutes]

variable (h : Available s) (hd : Δ ≤ 3)
include h hd

theorem moment_signed (g : Signed (Fin 2)) (w : Family) (hw : Function.Injective (locations w)) :
    moment a M (label V p) χ w = factor B g w * moment a M (label V p) χ (permute g w) := by
  have ht := Spin.kernel_turn a M h (1,g) rfl (tags (label V p) w)
    (tags (label V p) (permute g w)) (fun i => algebraMap ℝ B (g.sign (w.2 i).pin.2.2))
    (fun i => turn_input a M V p h hd (1,g) (w.2 i).pin.2.2 _ _ (rotate_signed a M V p hd g _)) hw
  rw [moment,moment,same_position,same_unit,ht]
  exact mul_left_comm ..

theorem value_signed (g : Signed (Fin 2)) (w : Family) :
    value a M φ (label V p) χ c w = factor J g w * value a M φ (label V p) χ c (permute g w) := by
  have he : Function.Injective (locations (permute g w)) ↔ Function.Injective (locations w) :=
    ⟨fun h i j hij => h (by rw [same_position]; exact hij),
      fun h i j hij => h (by rw [same_position] at hij; exact hij)⟩
  by_cases hw : Function.Injective (locations w)
  · rw [value,value,ite_eq_left hw,ite_eq_left (he.mpr hw),
      moment_signed a M χ V p h hd g w hw,map_mul,factor_map]
    exact mul_left_comm (c^w.1) _ _
  rw [value,value,ite_eq_right hw,ite_eq_right (he.not.mpr hw),mul_zero]

theorem balanced : Network.Flow.Mark.Balanced (functional a M φ (label V p) χ c) := by
  intro w _ hw
  have he : pins (permute halfTurn.2 w) = pins w := rfl
  have ht := value_signed a M φ χ c V p h hd halfTurn.2 w
  have hh : factor J halfTurn.2 w = -1 := by
    have hg (i : Fin 2) : halfTurn.2.sign i = -1 := rfl
    simp only [factor,hg,map_neg,map_one,prod_const,card_univ,Fintype.card_fin]
    have hz := congrArg (algebraMap ℝ J) (show (-1:ℝ)^w.1 = -1 from hw.neg_one_pow)
    simpa only [map_pow,map_neg,map_one] using hz
  rw [hh,neg_one_mul,(pinned a M φ (label V p) χ c) he] at ht
  let z := value a M φ (label V p) χ c w
  have hz : (2:ℝ) • z = 0 := by
    rw [two_smul]
    exact (congrArg (fun y => y + z) ht).trans (neg_add_cancel _)
  rw [functional_word]
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
