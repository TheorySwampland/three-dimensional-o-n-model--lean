module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Family.Pair

/-! Around one mark of a separated product the regulated insertion is the sum of
its output bands, up to any power of the cutoff radius. The error is uniform
in the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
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

open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff site)
open Letter.Period (seriesPartial)
open Smooth (Available Label Family columnLabel slotRead insertion insertionInput insertionScale)

variable {a M} {n q : ℕ} {T : ℝ} {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}

/-- The product of the remaining labels as a reading of the input in one slot. -/
def slotMap (P : Fin (q+1) → Label s) (i : Fin (q+1)) (k : ℕ) (Y : Fin (q+1) → Site) : Test →ₗ[R] R :=
  slotRead s (Smooth.batch P k ∘ i.succAbove) (Fin.cons (Y i) (Y ∘ i.succAbove))

theorem slotMap_apply (P : Fin (q+1) → Label s) (i : Fin (q+1)) (k : ℕ) (Y : Fin (q+1) → Site)
    (x : Test) : a.eval M (slotMap P i k Y x) =
      Product.joint a M (Function.update (Smooth.batch P k) i x) Y := by
  rw [slotMap,← Smooth.joint_slot,Smooth.joint_update]

theorem slotMap_insert (P : Fin (q+1) → Label s) (i : Fin (q+1)) (k : ℕ) (Y : Fin (q+1) → Site)
    (x : Test) (y : Site) : a.eval M (slotMap P i k Y (blend ((P i).input k) (linear (S y) x))) =
      Product.joint a M (Fin.cons x (Smooth.batch P k) : Fin (q+1+1) → Test) (Fin.cons (Y i+y) Y) := by
  rw [slotMap_apply,Smooth.joint_insert,← Smooth.joint_update,Smooth.pair_group]
  rfl

private def powerEntry (w : Letter.Period.Neutral s) (k : ℕ) (l i : Fin r) : MvPowerSeries (Fin r) ℝ :=
  (Smooth.insertionCorrection w^k) l i

theorem balanced_insertion {L : Fin r → Dual ℝ B} (hL : Balanced a M w L) (k : ℕ)
    (H : Test →ₗ[R] R) : ∑ i, L i (a.eval M (H (insertionInput w k i))) =
      (b^3)^k * ∑ i, L i (a.eval M (H (w.centered i))) := by
  let K := Smooth.insertionCorrection w
  have hK : K*(1+w.increment) = 1 := mul_eq_one_comm.mp (Smooth.insertion_mul w)
  have h₁ (k : ℕ) (l : Fin r) (x : B) : ∑ i, L i (a.eval M (powerEntry w k l i) * x) = L l x := by
    induction k generalizing l x with
    | zero =>
      rw [sum_eq_single_of_mem l (mem_univ l)]
      · rw [powerEntry,pow_zero,Matrix.one_apply_eq,map_one,one_mul]
      · intro i _ hi
        rw [powerEntry,pow_zero,Matrix.one_apply_ne hi.symm,map_zero,zero_mul,map_zero]
    | succ k ih =>
      have h₂ (i : Fin r) : ∑ j, powerEntry w (k+1) l j * blockEntry w j i = powerEntry w k l i := by
        change ∑ j, (K^(k+1)) l j * (1+w.increment) j i = (K^k) l i
        rw [← Matrix.mul_apply,pow_succ,mul_assoc,hK,mul_one]
      calc
        _ = ∑ j, ∑ i, L i (a.eval M (blockEntry w j i) * (a.eval M (powerEntry w (k+1) l j) * x)) :=
          sum_congr rfl fun j _ => (hL j _).symm
        _ = ∑ i, L i (a.eval M (powerEntry w k l i) * x) := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← h₂ i,map_sum,sum_mul,map_sum]
          refine sum_congr rfl fun j _ => congrArg (L i) ?_
          rw [map_mul]
          ring
        _ = _ := ih l x
  have h₃ (i : Fin r) : L i (a.eval M (H (insertionInput w k i))) =
      ∑ l, (b^3)^k * L i (a.eval M (powerEntry w k l i) * a.eval M (H (w.centered l))) := by
    rw [Smooth.insertionInput,Smooth.insertion_apply,map_sum]
    refine sum_congr rfl fun l _ => ?_
    have hs : insertionScale w k l i = C ((b^3)^k) * powerEntry w k l i := by
      rw [insertionScale,Real.rpow_ofNat]
      rfl
    have hq : a.eval M (C ((b^3)^k)) = algebraMap ℝ B ((b^3)^k) := (a.eval M).commutes _
    rw [hs,map_mul (a.eval M),hq,mul_assoc,← Algebra.smul_def,map_smul,smul_eq_mul]
  simp only [h₃]
  rw [sum_comm]
  simp only [← mul_sum,h₁]

private theorem box_mem {ι : Type} [Finite ι] {M : ℕ} {d : ι →₀ ℕ} :
    d ∈ Jet.box ι M ↔ ∀ j, d j ≤ M := by
  classical
  rw [Jet.box]
  exact Finset.mem_Iic.trans Iff.rfl

theorem partial_amount (M k p : ℕ) (i : Fin r) (x : Test) :
    amount v M k p (seriesPartial i x) ≤ (M+1:ℝ)*amount v (M+1) k p x := by
  let F (d : Fin r →₀ ℕ) := Meet.Reading.Orbit.Moment.size v.fixed k p (term d x).val
  let f (d : Fin r →₀ ℕ) := d+Finsupp.single i 1
  have hF (d) : 0 ≤ F d := Meet.Reading.Orbit.Moment.size_nonneg ..
  have h₁ (d : Fin r →₀ ℕ) (hd : d ∈ Jet.box (Fin r) M) :
      Meet.Reading.Orbit.Moment.size v.fixed k p (term d (seriesPartial i x)).val ≤ (M+1:ℝ)*F (f d) := by
    rw [seriesPartial,term_ofFn]
    refine (Letter.Period.Local.Control.size_smul ..).le.trans (mul_le_mul_of_nonneg_right ?_ (hF _))
    rw [Real.norm_of_nonneg (by positivity)]
    exact add_le_add (Nat.cast_le.mpr (box_mem.mp hd i)) le_rfl
  have h₂ : ∑ d ∈ Jet.box (Fin r) M, F (f d) = ∑ d ∈ (Jet.box (Fin r) M).image f, F d :=
    (sum_image fun _ _ _ _ h => add_right_cancel h).symm
  have h₃ : (Jet.box (Fin r) M).image f ⊆ Jet.box (Fin r) (M+1) := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    refine box_mem.mpr fun j => ?_
    refine add_le_add (box_mem.mp hc j) ?_
    rw [Finsupp.single_apply]
    split <;> simp
  calc
    _ ≤ ∑ d ∈ Jet.box (Fin r) M, (M+1:ℝ)*F (f d) := sum_le_sum h₁
    _ = (M+1:ℝ)*∑ d ∈ (Jet.box (Fin r) M).image f, F d := by rw [← mul_sum,h₂]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h₃ fun d _ _ => hF d)
      (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
