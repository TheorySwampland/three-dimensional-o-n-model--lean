module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Compare

/-!
# Selecting a field for which the whole transition zone has small response

Every site lies in a possible field block. Compare the response there
to the one obtained by activating that block, then sum over the finite
family of field profiles before selecting a single profile.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

open Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ t A B : ℝ}

def response (o : ↥(Pressure.volume R)) (t : ℝ) (w : Site → ℝ) :=
  Positive.U (Positive.W o) (ends R t + w) (Positive.u R t)

def localResponse (o : ↥(Pressure.volume R)) (L : ℕ) (t δ : ℝ) (S : Finset Site) :=
  response o t (bias L δ S)

theorem response_nonneg (o : ↥(Pressure.volume R)) (ht : 0 ≤ t) (w : Site → ℝ)
    (x : ↥(Pressure.volume R)) : 0 ≤ response o t w x :=
  Positive.U_nonneg o _ ht x

theorem cost_of_bound (ht : 0 < t) (hδ : 0 < δ) (o : ↥(Pressure.volume R))
    (h : Positive.cross (Positive.W o) (ends R t + bias L δ S)
      (bias L δ S) (Positive.u R t) ≤ B) :
    (∑ i ∈ region (Pressure.volume R) (zone R L),
      if ∃ j ∈ S, i.val ∈ move (center L j) (box L) then localResponse o L t δ S i else 0) ≤ B / δ := by
  rw [le_div_iff₀ hδ, mul_comm, Finset.mul_sum]
  refine le_trans ?_ h
  have hh := fun i : ↥(Pressure.volume R) => mul_nonneg (bias_nonneg hδ.le L S i.val)
    (response_nonneg o ht.le (bias L δ S) i)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (region (Pressure.volume R) (zone R L)))
    (fun i _ _ => hh i))
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : ∃ j ∈ S, i.val ∈ move (center L j) (box L)
  · rw [ite_eq_left hi, show bias L δ S i.val = δ from ite_eq_left hi]
    exact le_rfl
  · rw [ite_eq_right hi, mul_zero]
    exact hh i

theorem choose_response (hL : 0 < L) (hδ : 0 < δ) (ht : 0 < t)
    (o : ↥(Pressure.volume R)) (hA : 0 ≤ A)
    (h : ∀ S ∈ states R L, Positive.cross (Positive.W o) (ends R t + bias L δ S)
      (bias L δ S) (Positive.u R t) ≤ B)
    (he : ∀ S ∈ states R L, ∀ j ∈ sites R L, ∀ i,
      localResponse o L t δ S i ≤ A * localResponse o L t δ (Blocks.edit neighbors j S) i) :
    ∃ S ∈ states R L, (∑ i ∈ region (Pressure.volume R) (zone R L),
      localResponse o L t δ S i) ≤ A * 2^(129^3 : ℕ) * (B / δ) := by
  let X := region (Pressure.volume R) (zone R L)
  let U := localResponse o L t δ
  have hu := Blocks.average (G := sites R L) (X := X)
    (fun j i => i.val ∈ move (center L j) (box L)) U
    neighbors_self neighbors_symm (fun i => (neighbors_card i).le)
    (fun _ hx => cover hL (mem_region.mp hx))
    (fun S i => response_nonneg o ht.le _ i) hA
    (fun S hS j hj i _ _ => he S hS j hj i)
  have hc (S : Finset Site) (hs : S ∈ states R L) := cost_of_bound ht hδ o (h S hs)
  have hb : (∑ S ∈ states R L, ∑ i ∈ X, U S i) ≤
      A * 2^(129^3 : ℕ) * (∑ _S ∈ states R L, B / δ) :=
    by
      refine hu.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity))
      intro S hs
      refine le_trans ?_ (hc S hs)
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : ∃ j ∈ S, i.val ∈ move (center L j) (box L)
      · rw [ite_eq_left hi, ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right hi]
  rw [Finset.mul_sum] at hb
  by_contra! hno
  exact (Finset.sum_lt_sum_of_nonempty
    (show (states R L).Nonempty from ⟨_, Blocks.empty_mem _ _⟩) hno).not_ge hb

theorem cheap_response (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ R : ℕ, 64*L ≤ R →
      ∀ (o : ↥(Pressure.volume R)) (t : ℝ), 0 < t → ∃ S ∈ states R L,
        (∑ i ∈ region (Pressure.volume R) (zone R L),
          localResponse o L t (1 / Report.unit ν L) S i) ≤ C * Report.unit ν L := by
  obtain ⟨A, hA, he⟩ := Dose.replace hν ht
  obtain ⟨B, hB, hb⟩ := Positive.bound_middle ht
  obtain ⟨n, hn⟩ := eventually_atTop.mp hb
  refine ⟨A * 2^(129^3 : ℕ) * B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n, eventually_gt_atTop 0, he] with L hn' hL hc R hR o t ht'
  have hδ := one_div_pos.mpr (Report.unit_pos hν hL)
  rw [mul_assoc _ B, show B * Report.unit ν L = B / (1 / Report.unit ν L) from
    by rw [one_div, div_inv_eq_mul]]
  refine choose_response hL hδ ht' o hA.le (fun S hS =>
    hn R (by omega) o t ht' _ (bias_nonneg hδ.le L S) (bias_support hL hR hS _)) ?_
  intro S _ j hj i
  have h₁ (T : Finset Site) := add_nonneg (ends_nonneg ht'.le R) (bias_nonneg hδ.le L T)
  refine hc (center L j) _ o _ (Positive.W_nonneg R)
    (XY.freeCoupling_le Threshold.betaChi_pos.le le_rfl (Pressure.left_subset R))
    _ _ _ (h₁ S) (h₁ (Blocks.edit neighbors j S)) (u_nonneg ht'.le R)
    (local_le hL hR hj hδ.le S t) ?_ ?_ i
  · intro y hy
    exact local_le hL hR hj hδ.le _ _ y
      (mem_move_box.mpr ((mem_move_box.mp hy).trans (Nat.cast_le.mpr (by omega))))
  · exact fun _ hy => add_le_add le_rfl (edit_le hδ.le hy)

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
