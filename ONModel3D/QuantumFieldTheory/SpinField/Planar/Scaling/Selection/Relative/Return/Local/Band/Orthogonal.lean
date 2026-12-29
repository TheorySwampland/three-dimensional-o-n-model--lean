module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Frame

/-! Distinct ordinary multipliers have disjoint generalized
eigenspaces, coefficient by coefficient in the full formal ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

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

variable {S e : ℝ} {z : Frame s T d} (p : Rows z) (w : Frame s S e)

private theorem scale_interchange (x : Test) :
    (C ((width m:ℝ)^d) : R) • rescale s e x =
      (C ((width m:ℝ)^e) : R) • rescale s d x := by
  rw [rescale,rescale,LinearMap.smul_apply,LinearMap.smul_apply]
  exact smul_comm (C ((width m:ℝ)^d) : R) (C ((width m:ℝ)^e) : R) (posterior s x)

private theorem overlap_equation (i : I) (j : EnergyIndex v S e) :
    C ((width m:ℝ)^d) *
      (p.row i (w.column j) + ∑ k, w.increment k j * p.row i (w.column k)) =
    C ((width m:ℝ)^e) *
      (p.row i (w.column j) + ∑ k, z.increment i k * p.row k (w.column j)) := by
  have h := congrArg (p.row i) (scale_interchange (d := d) (e := e) (s := s) (w.column j))
  simp only [map_smul,smul_eq_mul,w.motion,p.motion,map_add,map_sum] at h
  exact h

theorem Rows.distinct (he : d ≠ e) (i : I) (j : EnergyIndex v S e) :
    p.row i (w.column j) = 0 := by
  have hn : (width m:ℝ)^d ≠ (width m:ℝ)^e := by
    have hmono : StrictMono (fun t : ℝ => (width m:ℝ)^t) :=
      fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (one_lt_two.trans v.wide) h
    exact hmono.injective.ne he
  apply eq_zero_iff_forall_coeff_zero.mpr
  intro a
  generalize h : a.degree = n
  induction n using Nat.strong_induction_on generalizing a i j with
  | ind n ih =>
    have hz (f : R) (hf : constantCoeff f = 0) (k : I) (l : EnergyIndex v S e) :
        coeff a (f * p.row k (w.column l)) = 0 := by
      rw [coeff_mul]
      refine sum_eq_zero fun b hb => ?_
      by_cases hb₀ : b.1 = 0
      · rw [hb₀,coeff_zero_eq_constantCoeff_apply,hf,zero_mul]
      have hadd := congrArg Finsupp.degree (mem_antidiagonal.mp hb)
      have hp := (Finsupp.degree_eq_zero_iff _).not.mpr hb₀
      rw [map_add,h] at hadd
      rw [ih _ (by omega : b.2.degree < n) k l b.2 rfl,mul_zero]
    have hcoeff := congrArg (coeff a) (overlap_equation p w i j)
    simp only [coeff_C_mul,map_add,map_sum,hz _ (z.zero _ _),hz _ (w.zero _ _),
      sum_const_zero,add_zero] at hcoeff
    exact (mul_eq_mul_right_iff.mp hcoeff).resolve_left hn

theorem Rows.project_other (he : d ≠ e) (j : EnergyIndex v S e) :
    p.operator (w.column j) = 0 := by
  rw [p.apply]
  exact sum_eq_zero fun i _ => by
    rw [p.distinct w he]
    exact zero_smul R (z.column i)

theorem Rows.separate {w : Frame s S e} (q : Rows w) (he : d ≠ e) (x : Test) :
    p.operator (q.operator x) = 0 := by
  rw [q.apply,map_sum]
  exact sum_eq_zero fun i _ => by
    rw [map_smul,p.project_other w he]
    exact smul_zero (A := Test) (q.row i x)

theorem Rows.read_project (i : I) (x : Test) :
    p.row i (p.operator x) = p.row i x := by
  rw [p.apply,map_sum]
  simp [map_smul,p.exact_column]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
