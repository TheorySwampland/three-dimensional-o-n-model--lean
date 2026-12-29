module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Weak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Extend
import Mathlib.Tactic.Ring

/-! # Uniform remote factorization in a spatial splitting -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open Filter
open scoped Topology InnerProductSpace
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open Lower.Splitting (Product pair rep inner_pair rep_pair)
open Lower.Contact (openSquare)
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Set ℂ → VonNeumannAlgebra H} {D E : Set ℂ}
variable {Ω : H}

private def deficit {ι : Type} [Fintype ι] (Ω : H)
    (p A : ι → H →L[ℂ] H) : Product H →L[ℂ] Product H :=
  ∑ i, (rep (A i) (p i) - (‖p i Ω‖ : ℂ)^2 • rep (A i) 1)

private theorem deficit_norm (hΩ : ‖Ω‖ = 1) (e : H ≃ₗᵢ[ℂ] Product H)
    (he : ∀ a ∈ M D, ∀ b ∈ (M E).commutant, ∀ x, e (a (b x)) = rep a b (e x))
    (hDE : D ⊆ E) (hg : Generated M)
    {ι : Type} [Fintype ι] (p A : ι → H →L[ℂ] H)
    (hpex : ∀ i, p i ∈ (M E).commutant)
    (hp : ∀ i, IsStarProjection (p i)) (hort : ∀ i j, i ≠ j → p i * p j = 0)
    (hsum : ∑ i, p i = 1) (hA : ∀ i, A i ∈ M D) (hnorm : ∀ i, ‖A i‖ ≤ 1) :
    ‖deficit Ω p A‖ ≤ 2 := by
  have hc (i : ι) : Commute (p i) (A i) :=
    (VonNeumannAlgebra.mem_commutant_iff.mp (hpex i) (A i) (hg.mono hDE (hA i))).symm
  have h₁ : ‖∑ i, p i * A i‖ ≤ 1 :=
    projection_sum_mul_le p hp hort hsum A zero_le_one hnorm hc
  have h₂ : ‖∑ i, (‖p i Ω‖ : ℂ)^2 • A i‖ ≤ 1 := calc
    _ ≤ ∑ i, ‖(‖p i Ω‖ : ℂ)^2 • A i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖p i Ω‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (hnorm i)
    _ = 1 := by rw [projection_sum_norm_sq p hp hort hsum Ω, hΩ, one_pow]
  have hbound : ‖(∑ i, p i * A i) - ∑ i, (‖p i Ω‖ : ℂ)^2 • A i‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simpa only [one_add_one_eq_two] using add_le_add h₁ h₂)
  apply opNorm_le_bound _ (by norm_num)
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  have hact : deficit Ω p A (e x) =
      e (((∑ i, p i * A i) - ∑ i, (‖p i Ω‖ : ℂ)^2 • A i) x) := by
    simp only [deficit, sum_apply, sub_apply, smul_apply, map_sub, map_sum, map_smul, mul_apply_eq_comp]
    rw [Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← he (A i) (hA i) (p i) (hpex i), ← mul_apply_eq_comp, (hc i).eq.symm, mul_apply_eq_comp]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← he (A i) (hA i) 1 (one_mem _)]
      rfl
  rw [hact, e.norm_map, e.norm_map]
  exact (((∑ i, p i * A i) - ∑ i, (‖p i Ω‖ : ℂ)^2 • A i)).le_of_opNorm_le hbound x

private theorem deficit_pair {ι : Type} [Fintype ι] (p A : ι → H →L[ℂ] H)
    (hp : ∀ i, IsStarProjection (p i)) (a b c d : H) :
    let B := ∑ i, ⟪a,A i c⟫_ℂ • p i
    ⟪pair a b, deficit Ω p A (pair c d)⟫_ℂ = ⟪b,B d⟫_ℂ - ⟪b,d⟫_ℂ * ⟪Ω,B Ω⟫_ℂ := by
  simp only [deficit, sum_apply, sub_apply, smul_apply, inner_sum, inner_sub_right, inner_smul_right,
    rep_pair, inner_pair, Finset.sum_sub_distrib, Finset.mul_sum, projection_inner (hp _)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (‖p i Ω‖ : ℂ)^2 * (⟪a,A i c⟫_ℂ * ⟪b,d⟫_ℂ) =
    ⟪b,d⟫_ℂ * (⟪a,A i c⟫_ℂ * (‖p i Ω‖ : ℂ)^2)
  ring

private theorem coefficient_norm {ι : Type} [Fintype ι] (p A : ι → H →L[ℂ] H)
    (hp : ∀ i, IsStarProjection (p i)) (hort : ∀ i j, i ≠ j → p i * p j = 0)
    (hsum : ∑ i, p i = 1) (hnorm : ∀ i, ‖A i‖ ≤ 1) (a c : H) :
    ‖∑ i, ⟪a,A i c⟫_ℂ • p i‖ ≤ ‖a‖ * ‖c‖ := by
  let w (i : ι) := ⟪a,A i c⟫_ℂ
  have h (i : ι) : p i * (w i • (1 : H →L[ℂ] H)) = w i • p i := by rw [mul_smul_comm,mul_one]
  change ‖∑ i, w i • p i‖ ≤ _
  simp_rw [← h]
  refine projection_sum_mul_le p hp hort hsum (fun i => w i • 1)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ (fun i => (Commute.one_right (p i)).smul_right _)
  intro i
  rw [norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) norm_id_le).trans ((norm_inner_le_norm _ _).trans ?_)
  have hAc : ‖A i c‖ ≤ ‖c‖ := by
    simpa only [one_mul] using le_of_opNorm_le (A i) (hnorm i) c
  exact mul_le_mul_of_nonneg_left hAc (norm_nonneg _)

private def tests (M : Set ℂ → VonNeumannAlgebra H) (D E : Set ℂ) (Ω : H) (r : ℝ) :
    Set (Product H →L[ℂ] Product H) :=
  {Z | ∃ (ι : Type) (f : Fintype ι) (p A : ι → H →L[ℂ] H),
    letI := f
    (∀ i, p i ∈ (M (openSquare 0 r)).commutant) ∧
    (∀ i, p i ∈ (M E).commutant) ∧ (∀ i, IsStarProjection (p i)) ∧
    (∀ i j, i ≠ j → p i * p j = 0) ∧ (∑ i, p i) = 1 ∧
    (∀ i, A i ∈ M D) ∧ (∀ i, ‖A i‖ ≤ 1) ∧ Z = deficit Ω p A}

/-- For a fixed spatial splitting, every increasingly distant finite
orthogonal resolution of the identity has uniformly small vacuum error. -/
theorem remote_tensor (hΩ : ‖Ω‖ = 1) (hg : Generated M)
    (hir : ∀ A ∈ (M Set.univ).commutant, ∃ c : ℂ, A = c • (1 : H →L[ℂ] H))
    (e : H ≃ₗᵢ[ℂ] Product H) (hDE : D ⊆ E)
    (he : ∀ a ∈ M D, ∀ b ∈ (M E).commutant, ∀ x, e (a (b x)) = rep a b (e x))
    (hfar : ∀ᶠ r : ℝ in atTop, E ⊆ openSquare 0 r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ {ι : Type} [Fintype ι] (p : ι → H →L[ℂ] H),
      (∀ i, p i ∈ (M (openSquare 0 r)).commutant) →
      (∀ i, IsStarProjection (p i)) → (∀ i j, i ≠ j → p i * p j = 0) →
      (∑ i, p i) = 1 → ∀ A : ι → H →L[ℂ] H, (∀ i, A i ∈ M D) → (∀ i, ‖A i‖ ≤ 1) →
      ‖∑ i, (⟪Ω,p i (A i Ω)⟫_ℂ - (‖p i Ω‖ : ℂ)^2 * ⟪Ω,A i Ω⟫_ℂ)‖ ≤ ε := by
  let S := tests M D E Ω
  have hnorm (r : ℝ) (Z) (hZ : Z ∈ S r) : ‖Z‖ ≤ 2 := by
    obtain ⟨ι,f,p,A,_,hex,hp,hort,hsum,hA,ha,rfl⟩ := hZ
    let := f
    exact deficit_norm hΩ e he hDE hg p A hex hp hort hsum hA ha
  have htest (a b c d : H) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ r : ℝ in atTop, ∀ Z ∈ S r, ‖⟪pair a b,Z (pair c d)⟫_ℂ‖ ≤ δ := by
    let K := ‖a‖ * ‖c‖ + 1
    have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) one_pos
    filter_upwards [remote_matrix hΩ hg hir b d (div_pos hδ hK)] with r hr Z hZ
    obtain ⟨ι,f,p,A,hpR,_,hp,hort,hsum,_,ha,rfl⟩ := hZ
    let := f
    let B := ∑ i, ⟪a,A i c⟫_ℂ • p i
    have hB : B ∈ (M (openSquare 0 r)).commutant :=
      sum_mem fun i _ => (M (openSquare 0 r)).commutant.toStarSubalgebra.smul_mem (hpR i) _
    have hb : ‖B‖ ≤ K := (coefficient_norm p A hp hort hsum ha a c).trans
      (le_add_of_nonneg_right zero_le_one)
    let B' := ((K⁻¹ : ℝ) : ℂ) • B
    have hB' : B' ∈ (M (openSquare 0 r)).commutant :=
      (M (openSquare 0 r)).commutant.toStarSubalgebra.smul_mem hB _
    have hb' : ‖B'‖ ≤ 1 := by
      simp only [B', norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hK.le)]
      exact (inv_mul_le_iff₀ hK).mpr (by simpa only [mul_one] using hb)
    have hfin := hr B' hB' hb'
    have heq : ⟪b,B' d⟫_ℂ - ⟪b,d⟫_ℂ * ⟪Ω,B' Ω⟫_ℂ =
        ((K⁻¹ : ℝ) : ℂ) * (⟪b,B d⟫_ℂ - ⟪b,d⟫_ℂ * ⟪Ω,B Ω⟫_ℂ) := by
      simp only [B', smul_apply, inner_smul_right]
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hK.le)] at hfin
    rw [deficit_pair p A hp]
    exact ((inv_mul_le_iff₀ hK).mp hfin).trans_eq (by field_simp [hK.ne'])
  have h := uniform_pair (F := atTop) (S := S) (by norm_num) hnorm htest (e Ω) (e Ω) ε hε
  filter_upwards [h, hfar] with r hr hf
  intro ι f p hpR hp hort hsum A hA ha
  have hpE (i : ι) : p i ∈ (M E).commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun X hX =>
      VonNeumannAlgebra.mem_commutant_iff.mp (hpR i) X (hg.mono hf hX)
  have hZ : deficit Ω p A ∈ S r := ⟨ι,f,p,A,hpR,hpE,hp,hort,hsum,hA,ha,rfl⟩
  have heq : ⟪e Ω,deficit Ω p A (e Ω)⟫_ℂ =
      ∑ i, (⟪Ω,p i (A i Ω)⟫_ℂ - (‖p i Ω‖ : ℂ)^2 * ⟪Ω,A i Ω⟫_ℂ) := by
    simp only [deficit,sum_apply,sub_apply,smul_apply,inner_sum,inner_sub_right,inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← he (A i) (hA i) (p i) (hpE i) Ω, ← he (A i) (hA i) 1 (one_mem _) Ω, e.inner_map_map,
      e.inner_map_map]
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp (hpE i) (A i) (hg.mono hDE (hA i))
    rw [← mul_apply_eq_comp, hc, mul_apply_eq_comp]
    rfl
  exact heq ▸ hr _ hZ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
