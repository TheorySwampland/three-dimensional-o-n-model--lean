module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Unfolding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Surgery.Piece
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Surgery.Piece
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restore a finite cut by a covering family of pieces. The wall bound
and the single-edge cost are uniform over the temperature band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic

open MeasureTheory StatisticalMechanics PhaseDiagram
open Planar.Recovery.Plane.Pressure.Thermal (Network Chart bondStart bondStop)
open Planar.Recovery.Plane.Pressure (center wall_uniform wall_disjoint restrict_integral increase attach)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono internalLift)

variable (β : Length.Band)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Twist (edgeCharge graphWeight_eq)
open Planar.Recovery.Plane.Pressure.Thermal.Network (SurgeryPiece sealed_restrict)

section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

theorem union_bound (G : Network V E) (A B : Finset E) :
    |value β G (A ∪ B) - value β G A| ≤ (β : ℝ) * B.card := by
  let d := coupling β (B \ A)
  let q := edgeCharge G.start G.stop
  have hd (e : E) : 0 ≤ d e := ite_nonneg (Length.in_band β.property).1.le le_rfl
  have he : XY.decrease (coupling β (A ∪ B)) d 1 = coupling β A := by
    funext e
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp [d, XY.decrease, coupling, ha, hb]
  have hs : ∑ e, d e = (↑(B \ A).card : ℝ) * (β : ℝ) := by
    simp only [d, coupling, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  have hc : ∑ e, d e ≤ (β : ℝ) * B.card := by
    rw [hs]
    calc
      _ = (β : ℝ) * (↑(B \ A).card : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
        (Length.in_band β.property).1.le
  have hz (S : Finset E) : XY.partition q (coupling β S) 1 = partition β G S := by
    unfold XY.partition partition weight q
    rw [graphWeight_eq]
  have h := XY.partition_bounds q (coupling β (A ∪ B)) hd 1 (t := 1) ⟨zero_le_one,le_rfl⟩
  simp only [he, hz] at h
  have hZ := (partition_pos β G (A ∪ B)).ne'
  have hlo := Real.log_le_log (mul_pos (Real.exp_pos _) (partition_pos β G (A ∪ B))) h.1
  have hhi := Real.log_le_log (partition_pos β G A) h.2
  rw [Real.log_mul (Real.exp_pos _).ne' hZ, Real.log_exp] at hlo hhi
  rw [abs_le]
  unfold value
  constructor <;> linarith only [hc,hlo,hhi]

end

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem surgery_piece {G H : Network V E} {cut A F : Finset E} {C : ℝ}
    (hC : ∀ r : ℕ, 1 ≤ r → Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C)
    (hF : F ⊆ cut) (hA : cutᶜ ⊆ A) (h : SurgeryPiece G H cut F) :
    |(value β G (A ∪ F) - value β G A) - (value β H (A ∪ F) - value β H A)| ≤
      max (2*betaChi) (2*C^2) := by
  rcases h with hcard | ⟨r,hr,c,d,hc,hd,hcut,hmatch,hnear⟩
  · have hβ : (β : ℝ) * F.card ≤ betaChi :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Length.in_band β.property).1.le).trans ((mul_one _).le.trans β.property.2)
    have hG := abs_le.mp ((union_bound β G A F).trans hβ)
    have hH := abs_le.mp ((union_bound β H A F).trans hβ)
    refine le_trans (abs_le.mpr ⟨?_,?_⟩) (le_max_left _ _)
    · linarith only [hG.1,hH.2]
    · linarith only [hG.2,hH.1]
  · have hreadA : c.retained A = d.retained A := c.match_retained d fun b => by
      by_cases hb : c.edge b ∈ cut
      · rw [hmatch b hb]
      · have hb' : d.edge b ∉ cut := fun he => hb ((hcut b).mpr he)
        exact iff_of_true (hA (Finset.mem_compl.mpr hb)) (hA (Finset.mem_compl.mpr hb'))
    have hreadF : c.retained F = d.retained F := c.match_retained d fun b => by
      by_cases hb : c.edge b ∈ cut
      · rw [hmatch b hb]
      · have hb' : d.edge b ∉ cut := fun he => hb ((hcut b).mpr he)
        exact iff_of_false (fun he => hb (hF he)) (fun he => hb' (hF he))
    have hadd : c.add A (c.retained F) = A ∪ F := by
      unfold Planar.Recovery.Plane.Pressure.Thermal.Chart.add
      rw [c.lift_retained fun e he => by
        obtain ⟨b,hb,_⟩ := hnear e he
        exact ⟨b,hb⟩]
    have hadd' : d.add A (c.retained F) = A ∪ F := by
      rw [hreadF, Planar.Recovery.Plane.Pressure.Thermal.Chart.add, d.lift_retained]
      intro e he
      obtain ⟨b,hb,_⟩ := hnear e he
      have hbc : c.edge b ∈ cut := by rw [hb]; exact hF he
      exact ⟨b,(hmatch b hbc).symm.trans hb⟩
    have hp := compare β c d A A hr (c.retained_near hnear) (sealed_restrict c hc A)
      (sealed_restrict d hd A) hreadA (hC r hr)
    rw [hadd,hadd'] at hp
    exact hp.trans (le_max_right _ _)

theorem surgery (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (β : Length.Band) {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
        (G H : Network V E) (cut : Finset E) (F : I → Finset E),
        (∀ e ∉ cut, G.start e = H.start e ∧ G.stop e = H.stop e) →
        (∀ i, F i ⊆ cut) →
        (∀ e ∈ cut, ∃ i, e ∈ F i) →
        (∀ i, SurgeryPiece G H cut (F i)) →
        |value β G Finset.univ - value β H Finset.univ| ≤ (Fintype.card I : ℝ)*K := by
  classical
  obtain ⟨C,hC⟩ := wall_uniform ht
  let K := max (2*betaChi) (2*C^2)
  refine ⟨K, (mul_nonneg zero_le_two betaChi_pos.le).trans (le_max_left _ _), ?_⟩
  intro β V E I _ _ _ _ _ G H cut F hoff hF hcover hpiece
  have hbase : value β G cutᶜ = value β H cutᶜ := by
    unfold value partition
    apply congrArg Real.log
    refine integral_congr_ae (.of_forall fun z => ?_)
    rw [weight_sum β G,weight_sum β H]
    apply congrArg Real.exp
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hs,ht⟩ := hoff e (Finset.mem_compl.mp he)
    rw [hs,ht]
  let active (s : Finset I) : Finset E := cutᶜ ∪ s.biUnion F
  let balance (s : Finset I) : ℝ := value β G (active s) - value β H (active s)
  have hadd (s : Finset I) (i : I) : active (insert i s) = active s ∪ F i := by
    simp only [active, Finset.biUnion_insert, Finset.union_left_comm,
      Finset.union_comm]
  have hin (s : Finset I) : |balance s| ≤ (s.card : ℝ) * K := by
    induction s using Finset.induction_on with
    | empty => simp [balance, active, hbase]
    | @insert i s hi ih =>
      have hp := surgery_piece β (A := active s) hC (hF i) Finset.subset_union_left (hpiece i)
      rw [← hadd s i] at hp
      have hstep : |balance (insert i s) - balance s| ≤ K := by
        calc
          _ = |(value β G (active (insert i s)) - value β G (active s)) -
              (value β H (active (insert i s)) - value β H (active s))| := by
            congr 1
            unfold balance
            ring
          _ ≤ _ := hp
      calc
        |balance (insert i s)| = |(balance (insert i s) - balance s) + balance s| := by
          rw [sub_add_cancel]
        _ ≤ |balance (insert i s) - balance s| + |balance s| := abs_add_le _ _
        _ ≤ K + (s.card : ℝ) * K := add_le_add hstep ih
        _ = _ := by rw [Finset.card_insert_of_notMem hi]; push_cast; ring
  have hfull : active Finset.univ = Finset.univ := by
    ext e
    simp only [active, Finset.mem_union, Finset.mem_compl, Finset.mem_biUnion, Finset.mem_univ,
      true_and, iff_true]
    by_cases he : e ∈ cut
    · exact Or.inr (hcover e he)
    · exact Or.inl he
  simpa only [balance,hfull,Finset.card_univ] using hin Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic
end
