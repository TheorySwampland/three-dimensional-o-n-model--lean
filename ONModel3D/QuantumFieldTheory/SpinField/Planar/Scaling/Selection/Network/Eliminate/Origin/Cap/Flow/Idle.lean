module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Histories which never occur still need a lattice sample. Zero
probes at distant places give the value zero at no cost. The readings
on the remaining histories are the only input of the motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow

open Critical Filter MeasureTheory NonGaussian
open Thermal.Exclusion.Delete.Exterior
open Thermal.Exclusion.Delete.Exterior.Shell hiding kernel
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready work)
open Packing (sites)
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Gap.Compact (ApartAt)
open Stress.Multiple.Expansion.Window (Table)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {r : ℕ → ℕ} {X : ℕ → Observable} {ι : Type} [Fintype ι] {A : Table ι}
    {s : Slots} {M : ℝ}

/-- Places for `k` idle probes next to a source of radius `n`. -/
def places (n k : ℕ) (i : Fin (k+1)) : Site :=
  if i = 0 then 0 else Pi.single 0 ((11*n+100*i.val : ℕ) : ℤ)

def widths (n k : ℕ) (i : Fin (k+1)) : ℕ := if i = 0 then n else 2

private theorem line (u v : ℤ) :
    dist (Pi.single 0 u : Site) (Pi.single 0 v) = |(u:ℝ)-v| := by
  rw [dist_eq_norm,← Pi.single_sub,Pi.norm_single,Int.norm_eq_abs]
  push_cast
  rfl

theorem places_apart (n k : ℕ) : ApartAt (places n k) (widths n k) := by
  intro i j hij
  have hs (i : Fin (k+1)) : places n k i =
      Pi.single 0 (if i = 0 then 0 else ((11*n+100*i.val : ℕ) : ℤ)) := by
    unfold places
    split_ifs <;> simp
  have hpos (i : Fin (k+1)) (h : i ≠ 0) : (1:ℝ) ≤ i.val := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun he => h (Fin.ext he)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  change 10*((widths n k i : ℝ)+widths n k j) < _
  rw [hs i,hs j,line]
  by_cases hi : i = 0
  · have hj : j ≠ 0 := fun he => hij (hi.trans he.symm)
    simp only [widths,ite_eq_left hi,ite_eq_right hj]
    push_cast
    rw [abs_sub_comm,sub_zero,abs_of_nonneg (by positivity)]
    linarith only [hpos j hj,hn]
  by_cases hj : j = 0
  · simp only [widths,ite_eq_right hi,ite_eq_left hj]
    push_cast
    rw [sub_zero,abs_of_nonneg (by positivity)]
    linarith only [hpos i hi,hn]
  simp only [widths,ite_eq_right hi,ite_eq_right hj]
  push_cast
  have hd : (1:ℝ) ≤ |(i.val:ℝ)-j.val| := by
    have : (1:ℤ) ≤ |(i.val:ℤ)-j.val| := Int.one_le_abs
      (sub_ne_zero.mpr fun he => hij (Fin.ext (by exact_mod_cast he)))
    exact_mod_cast this
  rw [show (11*(n:ℝ)+100*i.val)-(11*n+100*j.val) = 100*((i.val:ℝ)-j.val) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100)]
  linarith only [hd]

/-- The source together with `k` zero probes. -/
def idle {n : ℕ} {Y : Observable} (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box n : Set Site)) (hn : 2 ≤ n) (k : ℕ) : Motion.Front k n Y where
  center := places n k
  radius := widths n k
  read i := if i = 0 then Y else 0
  first := by simp [places]
  size := by simp [widths]
  near := by simp
  finite i := by
    split_ifs
    · exact hY
    · exact ⟨measurable_const,0,fun _ => by simp⟩
  localize i := by
    unfold widths
    split_ifs
    · exact hy
    · exact fun _ _ _ => rfl
  steps i := by
    unfold widths
    split_ifs
    · exact hn
    · exact le_rfl
  apart := places_apart n k

theorem idle_inside {n : ℕ} {Y : Observable} (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box n : Set Site)) (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n) :
    (idle hY hy hn k).inside (256*n) := by
  intro i x hx
  have hm : places n k i + (x-places n k i) ∈
      StatisticalMechanics.move (places n k i) (box (4*widths n k i)) := by
    rw [add_sub_cancel]
    exact hx
  have hx' := (PhaseDiagram.Pressure.box_mem_iff _ _).mp ((mem_move _ _).mp hm)
  refine (PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun j => ?_
  have hj := hx' j
  have hw : widths n k i ≤ n := by unfold widths; split_ifs <;> omega
  have hp : 0 ≤ places n k i j ∧ places n k i j ≤ (111*n : ℕ) := by
    unfold places
    split_ifs
    · simp
    · rcases eq_or_ne j 0 with rfl | he
      · rw [Pi.single_eq_same]
        have := i.isLt
        constructor
        · positivity
        · exact_mod_cast (show 11*n+100*i.val ≤ 111*n by omega)
      · rw [Pi.single_eq_of_ne he]
        constructor <;> positivity
  change -((4*widths n k i : ℕ) : ℤ) ≤ x j - places n k i j ∧
    x j - places n k i j ≤ ((4*widths n k i : ℕ) : ℤ) at hj
  have hle : ((4*widths n k i : ℕ) : ℤ) ≤ ((4*n : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 4 hw
  have he : ((256*n-1 : ℕ) : ℤ) = 256*n-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [he]
  push_cast at hp hle ⊢
  constructor <;> omega

theorem samples_zero (hr : Tendsto r atTop atTop)
    (hX : ∀ i, IsBoundedObservable (X i) ∧ DependsOn (X i) (box (r i) : Set Site))
    (hs : (sites s).Nonempty) (hM : 0 ≤ M) : Samples ν S z a r X A s M 0 := by
  intro ε hε
  refine Eventually.frequently ?_
  filter_upwards [hr.eventually_ge_atTop (max 2 (sites s).card)] with i hi
  have h₂ : 2 ≤ r i := (le_max_left ..).trans hi
  let w := idle (hX i).1 (hX i).2 h₂ (sites s).card
  have hz : w.total = 0 := by
    funext σ
    let j : Fin ((sites s).card+1) := Fin.succ ⟨0,Finset.card_pos.mpr hs⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    change (if j = 0 then X i else 0) _ = (0:ℝ)
    rw [ite_eq_right (Fin.succ_ne_zero _)]
    rfl
  refine ⟨w,idle_inside _ _ h₂ ((le_max_right ..).trans hi),
    ⟨(sites s).equivFin.symm,fun j => ?_⟩,?_⟩
  · have he : prediction (w.read j.succ) (w.radius j.succ) = 0 := by
      have : w.read j.succ = (0:ℝ) • (0 : Observable) := by
        change (if j.succ = 0 then X i else 0) = _
        rw [ite_eq_right (Fin.succ_ne_zero _),zero_smul]
      rw [this,Stress.Fixed.prediction_smul,abs_zero,zero_mul]
    exact he.trans_le (mul_nonneg hM (Packing.weight_pos (Packing.radius_pos _ _)).le)
  rw [hz]
  simpa using hε.le

/-- The input which remains: samples and stress readings for the
histories which occur. -/
theorem moves :
    ∃ L > (0:ℝ), ∀ᶠ ρ : ℝ in atTop, ∀ {a : ℕ → Spacing} {r : ℕ → ℕ} {X : ℕ → Observable}
      {ι : Type} [Fintype ι] {A : Table ι} {Δ R M : ℝ}, 0 ≤ M → Tendsto r atTop atTop →
      (∀ i, IsBoundedObservable (X i) ∧ DependsOn (X i) (box (r i) : Set Site)) →
      (∃ G : Slots → ℝ → ℝ, ∀ s, Valid s → Reached s → ∀ t ∈ Set.Icc (0:ℝ) 1,
        Samples ν S z a r X (move A Δ (ρ*R) t) s M (G s t) ∧
        ∃ Q : Point 2 → Stress.Tensor, Slotted G s ρ t Q ∧
          HasDerivAt (G s) (∫ y, work Q (rigid (sites s) ρ t) y) t) →
      Moves ν S z a r X A Δ R ρ L M := by
  obtain ⟨L,hL,hi⟩ := inserts
  refine ⟨L,hL,?_⟩
  filter_upwards [Flow.ready,eventually_gt_atTop (0:ℝ)] with ρ hready hρ
  intro a r X ι _ A Δ R M hM hr hX hG
  obtain ⟨G,hG⟩ := hG
  refine ⟨cut G,hi ρ hρ hready G fun s hs h t ht => (hG s hs h t ht).2,fun s hs t ht => ?_⟩
  by_cases h : Reached s
  · rw [cut_eq h]
    exact (hG s hs h t ht).1
  rw [cut,ite_eq_right h]
  refine samples_zero hr hX ?_ hM
  cases s with
  | nil => exact (h trivial).elim
  | cons p s => exact ⟨p.1,by simp [sites]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow
end
