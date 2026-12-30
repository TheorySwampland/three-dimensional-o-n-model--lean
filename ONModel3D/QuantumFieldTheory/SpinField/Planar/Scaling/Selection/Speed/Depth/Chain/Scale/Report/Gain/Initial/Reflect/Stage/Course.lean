module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stage.Mirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Iteration of a common price over a triangular array of paired coarse and fine layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Stage

open MeasureTheory Reference Carrier Readout
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (carryWord)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Real (sqrt)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {x y : Layer A} {v : Parameters}
    {K M m r t R : ℕ} {θ ζ U : ℝ} {X Y : Level K}
    {j : Fin (K^2+1)} {e : Bool × Bool} {z : Site}
    {n B : ℕ}

/-- A fixed sequence of clump levels leading to the final alarm threshold. -/
structure Course (v : Parameters) (K B M n m r t R : ℕ) (ζ : ℝ) where
  level : ℕ → Level K
  fits : ∀ i ≤ n, Fits v m r R t (level i)
  advance : ∀ i < n, Advance v M m r t ζ (level i) (level (i+1))
  last : (level n).exponent = v.g
  rate : v.a = 100*(B:ℝ)
  order : 1 ≤ B
  length : 10*(B:ℝ) ≤ v.g*n
  small : v.d ≤ 1/4
  ratio : v.d^(5*v.g) ≤ 1/2

theorem Frame.initial (F : Frame v β x m r R θ) (X : Level K) : F.Priced X 1 :=
  fun j e => ⟨F.base.first.initial (F.read X j e) _,F.base.second.initial (F.read X j e) _⟩

/-- Both types of side retain the same small positive reserve at every step. -/
theorem Course.iterate (h : Course v K B M n m r t R ζ) (hp : Plan A v K m t θ ζ)
    {Z : ℕ → Layer A} (F : ∀ i, i ≤ n → Frame v β (Z i) m r R θ)
    (L : ∀ i < n, Nonempty (Passage v M (Z i) (Z (i+1)))) :
    (F 0 (Nat.zero_le _)).Priced (h.level n) (v.d^(8*(B:ℝ))) := by
  let price : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 1
    (fun _ y => v.d^(5*v.g)*y + v.d^(v.a/4))
  have he (i : ℕ) : price (i+1) = v.d^(5*v.g)*price i + v.d^(v.a/4) := rfl
  have hreserve (i : ℕ) : v.d^v.a ≤ price i := by
    induction i with
    | zero => exact Real.rpow_le_one v.rates.pos.le v.rates.small v.rates.allowance
    | succ i ih =>
      rw [he]
      have h₀ := (Real.rpow_nonneg v.rates.pos.le _).trans ih
      exact (v.rates.weaker (by linarith only [v.rates.allowance] : v.a/4 ≤ v.a)).trans
        (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg v.rates.pos.le _) h₀))
  have hbound (s i : ℕ) (hi : s+i ≤ n) :
      (F i (by omega)).Priced (h.level s) (price s) := by
    induction s generalizing i with
    | zero => exact (F i (by omega)).initial _
    | succ s ih =>
      obtain ⟨w⟩ := L i (by omega)
      exact Frame.step hp (h.fits s (by omega)) (h.fits (s+1) (by omega))
        (h.advance s (by omega)) w (hreserve s) (ih i (by omega)) (ih (i+1) (by omega))
  have hfinal := absorb v.rates.pos h.small h.order h.length h.ratio (fun i _ => price i)
    (fun _ _ => le_rfl) (fun i _ _ => by
      rw [max_self,he,show v.a/4 = 25*(B:ℝ) by rw [h.rate]; ring])
  intro j e
  obtain ⟨hl,hr⟩ := hbound n 0 le_rfl j e
  exact ⟨hl.trans hfinal,hr.trans hfinal⟩

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
