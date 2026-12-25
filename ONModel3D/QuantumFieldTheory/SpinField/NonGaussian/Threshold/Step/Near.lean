module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step.Far
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Average.Background
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Box

/-! For bounded spans the near comparison only needs a small averaged magnetic
deficit at the outer scale. The deficit vanishes under the diagonal Wick
hypothesis. The comparison constant is chosen before the span, while the
admissible deficit and the first admissible scale are allowed to depend on it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step

open Filter MeasureTheory StatisticalMechanics Critical
open Bridge.Arm (IsVisit)
open Budget (dyadicLog)
open ArmLoss (Good)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}
  {F : Spacing → SpinConfiguration 2 → Field 2} {δ : ℝ}

/-- The comparison at a single outer scale of small deficit. No vanishing
hypothesis is needed. -/
theorem near_of_deficit (hν : IsFreeBoundaryState β ν) (hp : IsVisit β P)
    (hw : WindowBound ν) (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ M : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ B : ℕ, ∀ i j : ℕ,
      B ≤ i → i < j → j ≤ i + M → Good (dyadicLog (boxSum ν)) δ j →
        (∑ o ∈ box (3*2^j), ∑ z ∈ box (3*2^j), ∑ x ∈ box (3*2^j), ∑ y ∈ box (3*2^j),
          Bridge.deficit ν o z x y) / ((↑(2^j : ℕ) : ℝ)^3 * boxSum ν (2^j))^2 < η →
        k * visitRatio ν P (2^i) ≤ axialRatio ν P (2^j) := by
  obtain ⟨a,ha,hg⟩ := axial_lower_good hν hδ 2
  obtain ⟨θ,hθ,hθ',d,hd,hcone⟩ := Cone.comparison hν ha
  obtain ⟨c,hc,hvol⟩ := Region.cone_volume hθ hθ'
  obtain ⟨b,hb,hout⟩ := Region.outer_volume hθ hθ'
  refine ⟨gain a c d (d/2),gain_pos ha hc hd (half_pos hd),?_⟩
  intro M
  have hn (o z x y : Site) : 0 ≤ Bridge.deficit ν o z x y := by
    rw [free_unique hν free_boundary]
    exact Bridge.deficit_nonneg beta_pos.le o z x y
  have hη : 0 < b * (b * ((d*a)^2/2 * (c / ((2 : ℝ)^M)^3))) := by positivity
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (ht.eventually
    (hvol.and (hout.and hcone)))
  refine ⟨_,hη,B,?_⟩
  intro i j hi hij hm hj hsmall
  let u := (2:ℕ)^i
  let v := (2:ℕ)^j
  have huv : u ≤ v := Nat.pow_le_pow_right (by decide) hij.le
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := hu.trans_le huv
  have hspan : v ≤ 2^M * u := by
    unfold u v
    rw [← pow_add, Nat.add_comm M i]
    exact Nat.pow_le_pow_right (by decide) hm
  obtain ⟨S,hcard,hs⟩ := (hB i hi).1
  obtain ⟨⟨T,hsize,hT⟩,hcomp⟩ := (hB j (hi.trans hij.le)).2
  have hs' : S ⊆ box (2*v) := by
    intro z hz
    apply mem_box_norm.mpr
    refine ((hs z hz).norm_upper hθ').trans ?_
    change (u:ℝ) / 4 ≤ ↑(2*v)
    push_cast
    linarith only [(Nat.cast_le.mpr huv : (u:ℝ) ≤ v), Nat.cast_nonneg (α := ℝ) v]
  have ht' : T ⊆ box (2*v) := by
    intro x hx
    apply mem_box_norm.mpr
    rw [Nat.cast_mul,Nat.cast_two]
    exact (hT x hx).norm_upper hθ'
  obtain ⟨x,hx,y,hy,hl⟩ := Average.pair_small hn (Average.deficit_shift hν) (boxSum_pos hν v)
    hc hb (show 0 < (d*a)^2/2 by positivity) hsmall hu huv hspan hs' ht' hcard hsize
  have hpos : 0 < (S.card : ℝ) := (mul_pos hc (pow_pos (Nat.cast_pos.mpr hu) _)).trans_le hcard
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hco := hcomp (hg j hj) u hu huv
  have hyl := ((hco z (hs z hz)).2 y (hT y hy)).1
  have hxl (w) (hw' : w ∈ S) := ((hco w (hs w hw')).2 x (hT x hx)).2
  have hg' := density_lower hν (hg j hj)
  have hl' := Average.background_sum_lower hν hv ha hd hg' hyl hxl hl
  rw [← mul_one (gain a c d (d/2))]
  exact window_gain hν hp hw hθ' ha hc hd (half_pos hd) zero_le_one le_rfl hu huv hg'
    (hT x hx).norm_lower (hT y hy).norm_lower hyl hcard hs (by rw [mul_one]; exact hl')

theorem near (hν : IsFreeBoundaryState β ν) (hp : IsVisit β P)
    (hw : WindowBound ν) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ M : ℕ, 0 < M → ∃ B : ℕ, ∀ i j : ℕ,
      B ≤ i → i < j → j ≤ i + M → Good (dyadicLog (boxSum ν)) δ j →
        k * visitRatio ν P (2^i) ≤ axialRatio ν P (2^j) := by
  obtain ⟨k,hk,h⟩ := near_of_deficit hν hp hw hδ
  refine ⟨k,hk,fun M _ => ?_⟩
  obtain ⟨η,hη,B,hB⟩ := h M
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ht.eventually
    ((Charge.boxDeficit_three hν hF hW).eventually (gt_mem_nhds hη)))
  exact ⟨max A B,fun i j hi hij hm hj => hB i j ((le_max_right _ _).trans hi) hij hm hj
    (hA j (((le_max_left _ _).trans hi).trans hij.le))⟩

theorem steps (hν : IsFreeBoundaryState β ν) (hp : IsVisit β P)
    (hw : WindowBound ν) (hF : IsNormalized ν F) (hW : VanishingFourth ν F) :
    ArmLoss.Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P) :=
  fun _ hδ _ => of_estimates hν hp.pos hδ (far hν hp hw hδ) (near hν hp hw hF hW hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step
end
