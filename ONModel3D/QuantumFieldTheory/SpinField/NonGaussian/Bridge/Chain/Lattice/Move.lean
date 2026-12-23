module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Reading

/-! Moving the windows of a word by a small physical distance changes every reading by a small multiple of the same reading with slightly larger windows. The modulus depends on the profiles alone and holds at every scale and in every box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic (Label kernel)
open Harmonic.Spatial (point)
open Sector (residual)
open scoped Topology
variable {κ l : Type} [Fintype κ] [Fintype l] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site} {n L L' : ℕ} {p p' P : κ → Point 2 → ℝ} {q : κ ⊕ l → Label} {M M' r ε : ℝ}
  {a b : Point 2 → ℝ}

/-- A larger window: at least one within distance r of the support of the given profile. -/
structure Cover (a b : Point 2 → ℝ) (r : ℝ) : Prop where
  nonneg : 0 ≤ b
  one : ∀ X Y, a Y ≠ 0 → dist X Y ≤ r → 1 ≤ b X

/-- Continuous larger windows exist arbitrarily close to the support. -/
theorem exists_cover (ha : Bump a M L) (hr : 0 < r) (hr' : 3*r ≤ 1) :
    ∃ b : Point 2 → ℝ, Continuous b ∧ Bump b 1 (L+1) ∧ Cover a b r ∧
      ∀ X, b X ≠ 0 → ∃ Y, a Y ≠ 0 ∧ dist X Y ≤ 3*r := by
  let S := Metric.cthickening r (Function.support a)
  let b : Point 2 → ℝ := fun X => (thickenedIndicator hr S X : ℝ)
  have hn (X : Point 2) (hX : b X ≠ 0) : ∃ Y, a Y ≠ 0 ∧ dist X Y ≤ 3*r := by
    have h₁ : X ∈ Metric.thickening r S := by
      by_contra h
      exact hX (by change ((thickenedIndicator hr S X : NNReal):ℝ) = 0; rw [thickenedIndicator_zero hr S h]; rfl)
    obtain ⟨W,hW,hXW⟩ := Metric.mem_thickening_iff.mp h₁
    obtain ⟨Y,hY,hWY⟩ := Metric.mem_thickening_iff.mp
      (Metric.cthickening_subset_thickening' (by linarith only [hr] : 0 < 2*r) (by linarith only [hr] : r < 2*r) _ hW)
    exact ⟨Y,hY,(dist_triangle X W Y).trans (by linarith only [hXW,hWY])⟩
  refine ⟨b,NNReal.continuous_coe.comp (thickenedIndicator hr S).continuous,
    ⟨fun X => NNReal.coe_nonneg _,fun X => ?_,fun X hX => ?_⟩,⟨fun X => NNReal.coe_nonneg _,fun X Y hY hXY => ?_⟩,hn⟩
  · exact_mod_cast thickenedIndicator_le_one hr S X
  · obtain ⟨Y,hY,hXY⟩ := hn X hX
    have h₁ := ha.support Y hY
    have h₂ := norm_sub_norm_le X Y
    rw [← dist_eq_norm] at h₂
    push_cast
    linarith only [h₁,h₂,hXY,hr']
  · have h₁ : X ∈ S := Metric.mem_cthickening_of_dist_le X Y r _ hY hXY
    exact_mod_cast (thickenedIndicator_one hr S h₁).ge

theorem prod_close {x y z : κ → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxz : x ≤ z) (hyz : y ≤ z) (hε : 0 ≤ ε)
    (h : ∀ k, |x k-y k| ≤ ε*z k) : |∏ k, x k - ∏ k, y k| ≤ Fintype.card κ*ε*∏ k, z k := by
  classical
  have hs (s : Finset κ) : |∏ k ∈ s, x k - ∏ k ∈ s, y k| ≤ s.card*ε*∏ k ∈ s, z k := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
      have h₁ : ∏ k ∈ s, y k ≤ ∏ k ∈ s, z k := Finset.prod_le_prod₀ (fun k _ => hy k) fun k _ => hyz k
      have h₂ : 0 ≤ ∏ k ∈ s, y k := Finset.prod_nonneg fun k _ => hy k
      have hz : 0 ≤ z i := (hx i).trans (hxz i)
      have h₃ : x i*∏ k ∈ s, x k - y i*∏ k ∈ s, y k =
          x i*(∏ k ∈ s, x k - ∏ k ∈ s, y k) + (x i-y i)*∏ k ∈ s, y k := by ring
      rw [h₃]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (hx i),abs_of_nonneg h₂]
      have h₄ := mul_le_mul (hxz i) ih (abs_nonneg _) hz
      have h₅ := mul_le_mul (h i) h₁ h₂ (mul_nonneg hε hz)
      push_cast
      linarith only [h₄,h₅]
  simpa only [Finset.card_univ] using hs Finset.univ

/-- One modulus for all sufficiently small independent shifts. -/
theorem windows_close (hc : ∀ k, Continuous (p k)) (hp : ∀ k, Bump (p k) M L) (hM : 0 ≤ M)
    (hP : ∀ k, Cover (p k) (P k) r) (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : κ → Point 2, (∀ k, ‖h k‖ ≤ δ) → ∀ Y : κ → Point 2,
      |∏ k, p k (Y k-h k) - ∏ k, p k (Y k)| ≤ ε*∏ k, P k (Y k) := by
  let N := (Fintype.card κ:ℝ)*(M+1)^Fintype.card κ+1
  have hN : 0 < N := by positivity
  have hu (k : κ) : ∃ δ : ℝ, 0 < δ ∧ ∀ X Y : Point 2, dist X Y < δ → dist (p k X) (p k Y) < ε/N := by
    have hs : HasCompactSupport (p k) := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (L:ℝ)) fun X hX => by simpa using (hp k).support X hX
    obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp (hs.uniformContinuous_of_continuous (hc k)) (ε/N) (by positivity)
    exact ⟨δ,hd,fun X Y hXY => h hXY⟩
  choose δ hδ hh using hu
  obtain ⟨d,hd,hd'⟩ : ∃ d : ℝ, 0 < d ∧ ∀ k, d < δ k := by
    rcases isEmpty_or_nonempty κ with he | he
    · exact ⟨1,one_pos,fun k => he.elim k⟩
    · obtain ⟨k,hk⟩ := Finite.exists_min δ
      exact ⟨δ k/2,half_pos (hδ k),fun j => (half_lt_self (hδ k)).trans_le (hk j)⟩
  refine ⟨min d r,lt_min hd hr,fun h hle Y => ?_⟩
  have hcov (k : κ) (X : Point 2) (hX : dist (Y k) X ≤ r) : p k X ≤ (M+1)*P k (Y k) := by
    by_cases h0 : p k X = 0
    · rw [h0]; exact mul_nonneg (by linarith only [hM]) ((hP k).nonneg _)
    · have h₁ := (hP k).one _ X h0 hX
      have h₂ := (hp k).upper X
      nlinarith only [h₁,h₂,hM]
  have hdist (k : κ) : dist (Y k) (Y k-h k) ≤ min d r := by
    rw [dist_eq_norm,sub_sub_cancel]; exact hle k
  have hclose := prod_close (ε := ε/N) (x := fun k => p k (Y k-h k)) (y := fun k => p k (Y k))
    (z := fun k => (M+1)*P k (Y k)) (fun k => (hp k).nonneg _) (fun k => (hp k).nonneg _)
    (fun k => hcov k _ ((hdist k).trans (min_le_right _ _)))
    (fun k => hcov k _ (by rw [dist_self]; exact hr.le)) (by positivity) fun k => by
      by_cases h0 : p k (Y k-h k) = 0 ∧ p k (Y k) = 0
      · rw [h0.1,h0.2,sub_self,abs_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (by linarith only [hM]) ((hP k).nonneg _))
      have h₁ : 1 ≤ P k (Y k) := by
        rw [not_and_or] at h0
        rcases h0 with h0 | h0
        · exact (hP k).one _ _ h0 ((hdist k).trans (min_le_right _ _))
        · exact (hP k).one _ _ h0 (by rw [dist_self]; exact hr.le)
      have h₂ := hh k (Y k-h k) (Y k) (by
        rw [dist_comm]; exact ((hdist k).trans (min_le_left _ _)).trans_lt (hd' k))
      rw [Real.dist_eq] at h₂
      refine h₂.le.trans (le_mul_of_one_le_right (by positivity) ?_)
      nlinarith only [h₁,hM]
  refine hclose.trans ?_
  have hQ : 0 ≤ ∏ k, P k (Y k) := Finset.prod_nonneg fun k _ => (hP k).nonneg _
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hQ
  rw [show (Fintype.card κ:ℝ)*(ε/N)*(M+1)^Fintype.card κ = ε*((Fintype.card κ:ℝ)*(M+1)^Fintype.card κ/N) by ring]
  refine mul_le_of_le_one_right hε.le ((div_le_one hN).mpr (le_add_of_nonneg_right zero_le_one))

/-- Every box reading moves by a small multiple of the reading with larger windows. -/
theorem reading_move [DecidableEq κ] (hν : IsFreeBoundaryState betaChi ν)
    (hc : ∀ k, Continuous (p k)) (hp : ∀ k, Bump (p k) M L) (hM : 0 ≤ M)
    (hP : ∀ k, Cover (p k) (P k) r) (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : κ → Point 2, (∀ k, ‖h k‖ ≤ δ) → ∀ (Λ : Finset Site) (n : ℕ) (q : κ ⊕ l → Label)
      (z : l → ↥Λ), |reading Λ ν n (fun k Y => p k (Y-h k)) q z - reading Λ ν n p q z| ≤ ε*reading Λ ν n P q z := by
  obtain ⟨δ,hd,hh⟩ := windows_close hc hp hM hP hr hε
  refine ⟨δ,hd,fun h hle Λ n q z => ?_⟩
  rw [reading,reading,reading,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have hR := Sector.residual_nonneg (freeGraph betaChi_pos.le Λ) 1 (pos q (Sum.elim x z)) (neg q (Sum.elim x z))
  have hU : 0 < ∏ k, labelUnit ν n (q (.inl k)) := Finset.prod_pos fun k _ => labelUnit_pos hν n _
  rw [← sub_mul,abs_mul,abs_of_nonneg hR,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hR
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib,Finset.prod_div_distrib,← sub_div,abs_div,abs_of_pos hU,
    mul_div_assoc']
  exact div_le_div_of_nonneg_right (hh h hle fun k => point n (x k).val) hU.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
