module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Transport.Stencil
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! All three integer coordinates of a displacement inside the
terminal cell can be moved back after propagation, at a uniform
cost in the ordinary moments of one stationary representative. -/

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

open Digit.Hole (radius width_radius)

private def direction (i : Fin 3 × Bool) : Site :=
  Pi.single i.1 (if i.2 then 1 else -1)

private def count (c : Site) (i : Fin 3 × Bool) : ℕ :=
  (if i.2 then c i.1 else -c i.1).toNat

private theorem count_sum (c : Site) : ∑ i, count c i • direction i = c := by
  funext j
  rw [Finset.sum_apply,Fintype.sum_prod_type,sum_eq_single j]
  · rw [Fintype.sum_bool]
    simp only [Pi.smul_apply,direction,count,Pi.single_eq_same,ite_true,Bool.false_eq_true,
      ite_false,nsmul_eq_mul,mul_one,mul_neg]
    omega
  · intro k _ h
    simp [direction,h.symm]
  · simp

private theorem count_le {n : ℕ} {c : Site} (hc : c ∈ box (radius m n)) (i : Fin 3 × Bool) :
    (count c i:ℝ) ≤ b^n := by
  have hu := (norm_le_pi_norm c i.1).trans (mem_box_norm.mp hc)
  rw [Int.norm_eq_abs] at hu
  have h₀ : |c i.1| ≤ (radius m n:ℤ) := by exact_mod_cast hu
  obtain ⟨hl,hh⟩ := abs_le.mp h₀
  have hr := width_radius m n
  have h : count c i ≤ (width m)^n := by
    rw [← hr]
    unfold width count
    split <;> omega
  exact_mod_cast h

theorem restore (i : I) (L : Dual ℝ B) :
    ∃ k p : ℕ, 2 ≤ p ∧ ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (x : Test) (c : Site),
      c ∈ box (radius m n) →
        |L (V.entry a M i (((posterior s)^n) x))| ≤
          C * amount v M k p (Product.representative a M
            (((posterior s)^n) (linear (S c) x))) := by
  obtain ⟨G,⟨k,p,hp,C,hC,hg⟩,h⟩ := V.finite_stencil a M i L direction univ 0
  refine ⟨k,p,hp,C,hC,fun n x c hc => ?_⟩
  have hc' : -c ∈ box (radius m n) := by
    rw [mem_box_norm,norm_neg]
    exact mem_box_norm.mp hc
  have h' := h n (linear (S c) x) (count (-c)) (count_le hc')
  have he (y : Test) : linear (S 0) y = y := by
    rw [shiftMap_zero]
    exact Series.ext fun _ => rfl
  rw [count_sum,Product.shift_add_apply,neg_add_cancel,he,he] at h'
  exact h'.trans (hg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
