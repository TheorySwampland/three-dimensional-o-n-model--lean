module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Lattice
public import Mathlib.Tactic.Ring

/-! The mean increment of a random array under a displacement is at most the length
of the displacement times a bound for the slopes on families of bonds.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Site → Ω → ℝ}

private theorem natAbs_pred {t : ℤ} (h : 0 < t) : (t - 1).natAbs + 1 = t.natAbs := by omega

private theorem natAbs_succ {t : ℤ} (h : t < 0) : (t + 1).natAbs + 1 = t.natAbs := by omega

private theorem length_update (k : Site) (i : Fin 3) (d : ℤ)
    (h : (k i + d).natAbs + 1 = (k i).natAbs) :
    (∑ j, ((k + Pi.single i d : Site) j).natAbs) + 1 = ∑ j, (k j).natAbs := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (k j).natAbs) (Finset.mem_univ i)]
  have : ∑ j ∈ Finset.univ.erase i, ((k + Pi.single i d : Site) j).natAbs =
      ∑ j ∈ Finset.univ.erase i, (k j).natAbs := Finset.sum_congr rfl fun j hj => by
    simp [Finset.ne_of_mem_erase hj]
  rw [this, ← h, Pi.add_apply, Pi.single_eq_same]
  ring

theorem shift_le (hV : ∀ x, Integrable (V x) μ) {n : ℕ} {B : ℝ}
    (h : ∀ F : Finset LatticeBond, F.card ≤ n →
      ∑ e ∈ F, ∫ ω, |V (target e) ω - V e.1 ω| ∂μ ≤ B)
    (k : Site) (Q : Finset Site) (hQ : Q.card ≤ n) :
    ∑ x ∈ Q, ∫ ω, |V (x + k) ω - V x ω| ∂μ ≤ (∑ i, |(k i : ℝ)|) * B := by
  have hi (x y : Site) : Integrable (fun ω => |V x ω - V y ω|) μ := ((hV x).sub (hV y)).abs
  have hB (k' : Site) (i : Fin 3) :
      ∑ x ∈ Q, ∫ ω, |V (x + k' + Pi.single i 1) ω - V (x + k') ω| ∂μ ≤ B := by
    let f : Site ↪ LatticeBond := ⟨fun x => (x + k', i), fun x y h => add_right_cancel
      (congrArg Prod.fst h)⟩
    refine le_of_eq_of_le ?_ (h (Q.map f) (by rwa [Finset.card_map]))
    rw [Finset.sum_map]
    rfl
  have key (l : ℕ) : ∀ k : Site, (∑ i, (k i).natAbs) = l →
      ∑ x ∈ Q, ∫ ω, |V (x + k) ω - V x ω| ∂μ ≤ l * B := by
    induction l with
    | zero =>
      intro k hk
      have : k = 0 := funext fun i => Int.natAbs_eq_zero.mp
        (Finset.sum_eq_zero_iff.mp hk i (Finset.mem_univ i))
      simp [this]
    | succ l ih =>
      intro k hk
      obtain ⟨i, hn⟩ : ∃ i, k i ≠ 0 := by
        by_contra hc
        push Not at hc
        simp [hc] at hk
      have step (k' : Site) (hl : (∑ j, (k' j).natAbs) = l)
          (hs : ∑ x ∈ Q, ∫ ω, |V (x + k) ω - V (x + k') ω| ∂μ ≤ B) :
          ∑ x ∈ Q, ∫ ω, |V (x + k) ω - V x ω| ∂μ ≤ ((l + 1 : ℕ) : ℝ) * B := by
        have hp : ∑ x ∈ Q, ∫ ω, |V (x + k) ω - V x ω| ∂μ ≤
            ∑ x ∈ Q, (∫ ω, |V (x + k) ω - V (x + k') ω| ∂μ + ∫ ω, |V (x + k') ω - V x ω| ∂μ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← integral_add (hi _ _) (hi _ _)]
          exact integral_mono (hi _ _) ((hi _ _).add (hi _ _)) fun ω => abs_sub_le _ _ _
        rw [Finset.sum_add_distrib] at hp
        have := ih k' hl
        push_cast
        linarith
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · refine step (k + Pi.single i 1) ?_ ?_
        · have := length_update k i 1 (natAbs_succ hneg)
          omega
        · refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (hB k i)
          simp only [abs_sub_comm (V (x + k) _), ← add_assoc]
      · refine step (k + Pi.single i (-1)) ?_ ?_
        · have := length_update k i (-1) (natAbs_pred hpos)
          omega
        · refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (hB (k + Pi.single i (-1)) i)
          have : x + (k + Pi.single i (-1)) + Pi.single i 1 = x + k := by
            rw [Pi.single_neg]
            abel
          rw [this]
  have h := key _ k rfl
  refine h.trans_eq ?_
  push_cast [Nat.cast_natAbs]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
