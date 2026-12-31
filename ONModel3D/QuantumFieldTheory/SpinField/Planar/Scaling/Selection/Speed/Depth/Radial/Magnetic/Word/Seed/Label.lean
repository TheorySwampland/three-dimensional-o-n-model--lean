module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Prepared

/-! A single magnetic measurement and its lowest column agree below
the gap. Each further normalized input restores one inverse power of
the observed eigenvalue. -/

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

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)

variable {q : ℕ} {α : ℝ} {V : Spectrum s 3}
    {p : Letter.Period.Magnetic.Short.Spin.Seed v} {t : MvPowerSeries (Fin r) ℝ}

variable {a}

theorem opposite {e : ℝ} (h : Prepared a V p t α) (he : e ≤ α) (hne : e ≠ Δ)
    (c : Fin 2) (i : Band.EnergyIndex v 3 e) :
    V.entry a M i (embed (p.test c)) = 0 := by
  have hh := other_zero a M V h.full h.gap he hne
    (x := coord a M V e (embed (p.test c))) (by
      rw [rotate_coord a M V (he.trans h.upper),Smooth.turn,linear_embed,p.odd_test]
      have hz : embed (-(p.test c)) = -(embed (p.test c) : Test) := by
        apply Series.ext
        intro d
        rw [map_neg,term_embed,term_embed]
        split <;> simp
      funext j
      simp only [coord,hz,Band.Spectrum.entry,map_neg,Pi.neg_apply])
  exact congrFun hh i

theorem above (h : Prepared a V p t α) (c : Fin 2) :
    V.Above a M Δ (embed (p.test c)) :=
  fun _ he => opposite M h (he.le.trans h.lower) he.ne c

theorem remainder (h : Prepared a V p t α) (c : Fin 2) :
    V.Above a M α (embed (p.test c) - (label V p c).input 0) := by
  intro e he i
  rw [Band.Spectrum.entry,map_sub,map_sub,sub_eq_zero]
  by_cases hd : e = Δ
  · subst e
    exact (congrFun (column_label a M V p c) i).symm
  have hh : V.entry a M i ((label V p c).input 0) = 0 := by
    rw [Smooth.Label.input,Band.Frame.normalized_zero,Band.Frame.synth_apply,
      Band.Spectrum.entry,map_sum,map_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [map_smul,smul_eq_mul,(V.dual e).distinct (label V p c).frame
      (show e ≠ (label V p c).energy from hd),mul_zero,map_zero]
  exact (opposite M h he.le hd c i).trans hh.symm

theorem advance_power {P : Label s} (h : Advances a M (a.eval M t) P) (n : ℕ) :
    Scaled a M ((a.eval M t)^n) (P.input 0) (P.input n) := by
  intro H
  induction n with
  | zero => rw [pow_zero,one_mul]
  | succ n ih =>
    have hs := h (n+1) H
    rw [P.advance_input] at hs
    rw [ih,hs,pow_succ,mul_assoc]

theorem restore (h : Prepared a V p t α) (c : Fin q → Fin 2) (n : ℕ) (x : Fin q → Site) :
    joint a M (batch (label V p ∘ c) n) x =
      ((a.eval M (t⁻¹))^q)^n * joint a M (batch (label V p ∘ c) 0) x := by
  have ht : constantCoeff t ≠ 0 := by
    rw [h.base]
    exact (Real.rpow_pos_of_pos (zero_lt_two.trans v.wide) _).ne'
  have hh := Scaled.group (s := s) (f := batch (label V p ∘ c) 0)
    (g := batch (label V p ∘ c) n) (fun i => advance_power M
      (advances a M V p h.available (h.lower.trans h.upper) (a.eval M t) (c i) (h.step M (c i))) n)
    (indices q) x (reading s.dynamics.Q)
  rw [show (indices q).length = q by simp [indices],← pow_mul,mul_comm n q,pow_mul] at hh
  unfold Product.joint Product.observation
  rw [hh,← mul_assoc,← mul_pow,← mul_pow,← map_mul,MvPowerSeries.inv_mul_cancel _ ht,
    map_one,one_pow,one_pow,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
