module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Transport.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! The value of a low row after shifting the initial test inside
one terminal block is bounded by finitely many integer translates
of the propagated test. Neither the stencil nor its weights grow
with depth. -/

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

private theorem stencil (i : I) (u : Site) (L : Dual ℝ B) :
    ∃ N : ℕ, ∀ (x : Test) (n t : ℕ), (t:ℝ) ≤ b^n →
      |L (V.entry a M i (((posterior s)^n) (linear (S (t • u)) x)))| ≤
        ∑ k ∈ range N, ∑ j ∈ range N, |Local.weight N k j| *
          |L (V.entry a M i (linear (S (j • u)) (((posterior s)^n) x)))| := by
  obtain ⟨N,_,h⟩ := (V.dual d).polynomial a M V.cutoff
    (level_range (level_mem i)).2 V.outside V.inside u
  refine ⟨N,fun x n t ht => ?_⟩
  rw [V.at_fraction a M h i x n t,map_sum]
  have hr : 0 ≤ (t:ℝ)/b^n := by positivity
  have hs : (t:ℝ)/b^n ≤ 1 :=
    (div_le_one (pow_pos (zero_lt_two.trans v.wide) n)).mpr ht
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (pow_nonneg hr _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr hs)).trans ?_
  rw [Rows.power_apply,Local.coefficient,map_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [map_smul,smul_eq_mul,abs_mul]
  exact le_rfl

private theorem fixed_cost (i : I) (L : Dual ℝ B) (u : Site) :
    Priced v M (fun x => |L (V.entry a M i (linear (S u) x))|) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := V.entry_priced a M i L
  refine ⟨k+1,p,hp,C*(4*2^k*(‖u‖+2)^(k+1)),by positivity,fun x => ?_⟩
  dsimp only
  rw [← Real.norm_eq_abs,mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (Product.shift_amount v M k hp u x) hC)
theorem finite_stencil (i : I) (L : Dual ℝ B) {ι : Type*} (U : ι → Site)
    (J : Finset ι) (w : Site) :
    ∃ G, Priced v M G ∧ ∀ (n : ℕ) (x : Test) (t : ι → ℕ),
      (∀ i, (t i:ℝ) ≤ b^n) →
      |L (V.entry a M i (linear (S w)
        (((posterior s)^n) (linear (S (∑ k ∈ J, t k • U k)) x))))| ≤
          G (Product.representative a M (((posterior s)^n) x)) := by
  induction J using Finset.induction_on generalizing w with
  | empty =>
    refine ⟨_,V.fixed_cost a M i L w,fun n x t _ => ?_⟩
    have he : linear (S 0) x = x := by
      rw [shiftMap_zero]
      exact Series.ext fun c => (term_linear ..).trans rfl
    rw [sum_empty,he]
    have hz := (Product.representative_agrees a M (((posterior s)^n) x)).map (linear (S w))
    exact le_of_eq (congrArg (fun z => |L z|) (hz.scalar ((V.dual d).row i)).symm)
  | @insert α J hα ih =>
    obtain ⟨N,hN⟩ := V.stencil a M i (U α) L
    choose G hG h using fun j : ℕ => ih (j • U α + w)
    have hp (k) : Priced v M
        (fun x => ∑ j ∈ range N, |Local.weight N k j| * G j x) :=
      Priced.sum fun j _ => (hG j).smul (abs_nonneg (Local.weight N k j))
    refine ⟨_,Priced.sum (fun k (_ : k ∈ range N) => hp k),fun n x t ht => ?_⟩
    let y := linear (S (∑ k ∈ J, t k • U k)) x
    let z := linear (S ((width m)^n • w)) y
    have he :
        linear (S w) (((posterior s)^n) (linear (S (∑ k ∈ insert α J, t k • U k)) x)) =
          ((posterior s)^n) (linear (S (t α • U α)) z) := by
      rw [sum_insert hα,Band.Path.shift_power]
      dsimp only [z,y]
      rw [Product.shift_add_apply,Product.shift_add_apply,Product.shift_add_apply,
        add_left_comm,add_assoc]
    rw [he]
    refine (hN z n (t α) (ht α)).trans (sum_le_sum fun k _ => sum_le_sum fun j _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    dsimp only [z]
    rw [← Band.Path.shift_power,Product.shift_add_apply]
    exact h j n x t ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
