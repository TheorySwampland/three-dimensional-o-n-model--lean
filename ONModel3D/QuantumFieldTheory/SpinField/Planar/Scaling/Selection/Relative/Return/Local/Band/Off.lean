module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Price

/-! At one digit the change of a translated reading is a fixed linear
combination of strictly lower energy coordinates. The finite list of
digit choices gives an estimate independent of the position and step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Mark.Shift (lift_level)
open Letter.Center (reading)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "I" => EnergyIndex v T d

open Finset
open Letter.Period (StationaryCoordinates)
open Meet.Restart.Layer (shiftMap shiftMap_zero)
open UniqueCFT.Rigidity.Arc (QuotientRing)

variable (V : Spectrum s T)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path (Priced Growth amount walk Ready)
open Letter.Period.Local.Control (Bound size_smul size_mono)
open Letter.Period.Mark
open Letter.Period.Mark.Slice (Order move move_apply order_move order_zero order_top)
open UniqueCFT.Rigidity.Arc (Jet)
open Meet.Reading.Orbit.Moment (size size_nonneg)

open Digit.Hole (digit digit_mem)

def shifted (i : I) (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :=
  L (V.entry a M i (linear (S (digit m t u)) (walk s u t x)))

def off (i : I) (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :=
  V.shifted a M i L u t x - V.value a M i L u t x

theorem off_cost {γ : ℝ}
    (hl : ∀ e ≤ d-1, ∀ (j : EnergyIndex v T e) (D : Dual ℝ B),
      V.Cost a M γ (V.value a M j D)) (i : I) (L : Dual ℝ B) :
    V.Cost a M γ (V.off a M i L) := by
  let F (y u : Site) (t : ℕ) (x : Test) :=
    L (V.entry a M i (linear (S y) (walk s u t x))) - V.value a M i L u t x
  have hf (y : Site) : V.Cost a M γ (F y) := by
    obtain ⟨N,H,h⟩ := V.slot a M y i
    let K (k : ℕ) (j : EnergyIndex v T (d-k)) := V.value a M j (move L (H k j))
    have hK (k) (hk : k ∈ (range N).erase 0) :
        V.Cost a M γ (fun u t x => ∑ j, K k j u t x) := by
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_erase.mp hk).1
      exact Cost.sum (K := K k) fun j _ => hl _ (sub_le_sub_left hk' d) j _
    have hsum := Cost.sum (K := fun k u t x => ∑ j, K k j u t x) hK
    refine hsum.congr fun u t x _ => ?_
    simp only [F,K,value,move_apply,h,map_add,map_sum,add_sub_cancel_left]
  exact Cost.select (K := F) (U := box m) (fun y _ => hf y)
    (fun u t => digit m t u) (fun u t => digit_mem m t u)

theorem shifted_cost {γ : ℝ} {i : I} {L : Dual ℝ B}
    (h : V.Cost a M γ (V.value a M i L)) (he : V.Cost a M γ (V.off a M i L)) :
    V.Cost a M γ (V.shifted a M i L) := by
  refine (he.add h).congr fun u t x _ => ?_
  rw [off,sub_add_cancel]

theorem value_step (i : I) (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :
    V.value a M i L u (t+1) x =
      b^(-d) * (V.value a M i L u t x + (V.off a M i L u t x +
        ∑ j, V.shifted a M j (move L (a.eval M ((V.layer d).increment i j))) u t x)) := by
  rw [value,Path.walk_succ,motion,map_smul,smul_eq_mul,map_add,map_sum,
    ← add_assoc,off,add_sub_cancel]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
