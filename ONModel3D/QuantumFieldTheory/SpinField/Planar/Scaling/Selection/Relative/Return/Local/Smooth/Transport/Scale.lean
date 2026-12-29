module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path

/-! Translate before iterating, then reconstruct from a fixed stencil
on the output. The interpolation argument divides the original
displacement by the exact block width at this depth. -/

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

variable {u : Site} {N : ℕ}

private theorem propagated (h : (V.dual d).Polynomial a M u N) (i : I)
    (x : Test) (n : ℕ) :
    ∃ f : ℕ → B, ∀ t : ℕ,
      V.entry a M i (((posterior s)^n) (linear (S (t • u)) x)) =
        ∑ k ∈ range N, (t:ℝ)^k • f k := by
  induction n generalizing i with
  | zero =>
    refine ⟨fun k => a.eval M ((V.dual d).power u N k i x),fun t => ?_⟩
    rw [pow_zero,one_apply_eq_self]
    exact h i x t
  | succ n ih =>
    choose f hf using ih
    let c (k) := f i k + ∑ j, a.eval M ((V.layer d).increment i j) * f j k
    refine ⟨fun k => (b^(-d)) • c k,fun t => ?_⟩
    rw [pow_succ',mul_apply_eq_comp,motion]
    simp only [hf,c,mul_sum,mul_smul_comm,smul_add,smul_sum,sum_add_distrib]
    rw [sum_comm (s := univ) (t := range N)]
    simp_rw [smul_comm (b^(-d)) ((t:ℝ)^_ : ℝ)]

theorem at_fraction (h : (V.dual d).Polynomial a M u N)
    (i : I) (x : Test) (n t : ℕ) :
    V.entry a M i (((posterior s)^n) (linear (S (t • u)) x)) =
      ∑ k ∈ range N, ((t:ℝ)/b^n)^k •
        a.eval M ((V.dual d).power u N k i (((posterior s)^n) x)) := by
  obtain ⟨f,hf⟩ := V.propagated a M h i x n
  let g := fun k => a.eval M ((V.dual d).power u N k i (((posterior s)^n) x))
  have he (j : ℕ) :
      (∑ k ∈ range N, (j:ℝ)^k • g k) =
        ∑ k ∈ range N, (j:ℝ)^k • ((b^n)^k • f k) := by
    refine (h i (((posterior s)^n) x) j).symm.trans ?_
    rw [Band.Path.shift_power,← mul_smul]
    change V.entry a M i _ = _
    rw [hf]
    simp only [Nat.cast_mul,Nat.cast_pow,mul_pow,mul_smul]
    exact sum_congr rfl fun k _ => smul_comm ..
  rw [hf]
  refine sum_congr rfl fun k hk => ?_
  have hg := Local.unique_expansion g (fun j => (b^n)^j • f j) N he k (mem_range.mp hk)
  change _ = _ • g k
  have hw : 0 < b := zero_lt_two.trans v.wide
  rw [hg,smul_smul,← mul_pow,div_mul_cancel₀ _ (pow_pos hw n).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
