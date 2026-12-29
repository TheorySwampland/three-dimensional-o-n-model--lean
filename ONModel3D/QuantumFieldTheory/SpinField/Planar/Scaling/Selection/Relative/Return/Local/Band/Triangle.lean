module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Digit.Scale

/-! Lattice translation is strictly triangular off the identity,
with a gap of one for each positive power of the displacement. This
is the same finite-band decomposition at all lattice positions. -/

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

def entry (i : I) (x : Test) : B := a.eval M ((V.dual d).row i x)

theorem motion (i : I) (x : Test) :
    V.entry a M i (posterior s x) = (b^(-d)) •
      (V.entry a M i x + ∑ j, a.eval M ((V.layer d).increment i j) * V.entry a M j x) := by
  have h := congrArg (a.eval M) ((V.dual d).motion i x)
  rw [rescale,LinearMap.smul_apply,map_smul,smul_eq_mul,map_mul,c_eq_algebraMap,
    AlgHom.commutes,← Algebra.smul_def] at h
  simp only [map_add,map_sum,map_mul] at h
  have hb : 0 < b := zero_lt_two.trans v.wide
  unfold entry
  rw [← h,Real.rpow_neg hb.le,inv_smul_smul₀ (Real.rpow_pos_of_pos hb _).ne']

theorem translates (hd : d ≤ T) (u : Site) :
    ∃ (N : ℕ) (H : ∀ k : ℕ, I → EnergyIndex v T (d-k) → B),
      ∀ (i : I) (x : Test) (n : ℕ),
        V.entry a M i (linear (S (n • u)) x) =
          V.entry a M i x + ∑ k ∈ (range N).erase 0,
            (n:ℝ)^k • ∑ j, H k i j * V.entry a M j x := by
  let p := V.dual d
  obtain ⟨N,hN,hp⟩ := p.polynomial a M V.cutoff hd V.outside V.inside u
  let H (k : ℕ) (i : I) (j : EnergyIndex v T (d-k)) :=
    a.eval M (p.power u N k i ((V.layer (d-k)).column j))
  refine ⟨N,H,fun i x n => ?_⟩
  have h0 : linear (S ((0:ℕ) • u)) x = x := by
    rw [zero_smul,shiftMap_zero]
    apply Series.ext
    intro c
    rfl
  have hconst : V.entry a M i x = a.eval M (p.power u N 0 i x) := by
    have h := hp i x 0
    rw [h0,sum_eq_single_of_mem 0 (mem_range.mpr hN),pow_zero,one_smul] at h
    · exact h
    intro k _ hne
    rw [Nat.cast_zero,zero_pow hne,zero_smul]
  refine (hp i x n).trans ?_
  rw [← add_sum_erase _ _ (mem_range.mpr hN),pow_zero,one_smul,hconst]
  refine congrArg (_ + ·) (sum_congr rfl fun k hk => ?_)
  have hk' := mem_range.mp (mem_of_mem_erase hk)
  have hle : d-k ≤ T := (sub_le_self _ (Nat.cast_nonneg _)).trans hd
  apply congrArg ((n:ℝ)^k • ·)
  exact (V.dual (d-k)).factor (a.eval M) (a.eval_tail M) V.cutoff hle V.outside
    V.inside (p.power u N k) (V.layer d).increment (V.layer d).zero (hp.scale hk') i x

theorem slot (u : Site) (i : I) :
    ∃ (N : ℕ) (H : ∀ k : ℕ, EnergyIndex v T (d-k) → B), ∀ x : Test,
        V.entry a M i (linear (S u) x) =
          V.entry a M i x + ∑ k ∈ (range N).erase 0, ∑ j, H k j * V.entry a M j x := by
  obtain ⟨N,H,h⟩ := V.translates a M (level_range (level_mem i)).2 u
  refine ⟨N,fun k => H k i,fun x => ?_⟩
  simpa only [one_smul,Nat.cast_one,one_pow] using h i x 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
