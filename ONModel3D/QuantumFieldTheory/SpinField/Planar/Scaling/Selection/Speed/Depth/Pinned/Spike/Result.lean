module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Far
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Large values of the smooth sum of N cubed cell readings. Their k-th
moment in the free box of the large cell is at most of order N to the
power 3-k, relative to the k-th moment of one reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed (exterior)
open Stress.Fixed.Construction (freeCube)
open Chain.Scale.Report.Gain.Carrier (smooth reading)
open Recovery.Layer.Band (Tree.combine)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {n m L k : ℕ}

private theorem kept_mono {H H' ε δ : ℝ} (h : H ≤ H') (σ : Ω) : kept ν m L k H' ε δ σ ≤ kept ν m L k H ε δ σ := by
  by_cases hc : H' < |level ν m σ| ∧ ε * |level ν m σ| ≤ δ * near ν m L σ
  · exact ((ite_eq_left hc).trans (ite_eq_left ⟨h.trans_lt hc.1,hc.2⟩).symm).le
  · exact (ite_eq_right hc).trans_le (kept_nonneg σ)

private theorem cell_in (hn : 1 ≤ n) {e : Site} (he : e ∈ box (4*n)) : cellAt m e ∈ box (32*((2*n+1)*(2*m+1))) := mem_box_iff.mpr fun j => by
  have h := mem_box_iff.mp he j
  rw [cellAt_apply]
  have hs : (0:ℤ) ≤ 2*m+1 := by positivity
  have h₁ := mul_le_mul_of_nonneg_left h.1 hs
  have h₂ := mul_le_mul_of_nonneg_left h.2 hs
  have h₃ : (0:ℤ) ≤ (2*m+1)*n := by positivity
  push_cast at h₁ h₂ ⊢
  constructor <;> nlinarith only [h₁,h₂,h₃,hs]

private theorem cell_moment : ∃ C : ℝ, 0 < C ∧ ∀ (ν : ProbabilityMeasure Ω) (n m k : ℕ), 1 ≤ n → ∀ e ∈ box (4*n), ∀ B : ℝ,
    (∫ σ, |level ν m σ|^k ∂(freeCube (32*(2*m+1))).toMeasure) ≤ B →
    ((∫ σ, |item ν m e σ|^k ∂(freeCube (32*((2*n+1)*(2*m+1)))).toMeasure) ≤ C*B) ∧
    ∀ f ∈ box (4*n), (∃ j, 512 < |f j - e j|) → ∀ w : ℝ, 0 < w → ∀ D : ℝ, 0 < D → B = D^k →
      (∫ σ, |item ν m e σ|^k * (if w < |item ν m f σ| then (1:ℝ) else 0) ∂(freeCube (32*((2*n+1)*(2*m+1)))).toMeasure) ≤ C*(D^k*(D/w)^k) := by
  obtain ⟨C,hC,h⟩ := product_cube
  refine ⟨max C (C^2),lt_max_of_lt_left hC,fun ν n m k hn e he B hB => ?_⟩
  let R := 32*((2*n+1)*(2*m+1))
  have hR : 2*(32*(2*m+1)) ≤ R := by
    simp only [R]
    calc
      _ = 32*(2*(2*m+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right _ (by omega))
  have hp := level_power ν m k
  have habs (σ : Ω) : |(|level ν m σ|^k)| = |level ν m σ|^k := abs_of_nonneg (by positivity)
  have hB₀ : 0 ≤ B := (integral_nonneg fun σ => by positivity).trans hB
  constructor
  · have h₁ := h R 1 (32*(2*m+1)) (by omega) hR (fun _ => cellAt m e) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ => cell_in hn he) (fun _ => fun σ => |level ν m σ|^k) (fun _ => hp)
    simp only [Fin.prod_univ_one,pow_one,habs] at h₁
    exact h₁.trans ((mul_le_mul_of_nonneg_left hB hC.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB₀))
  · intro f hf hfar w hw D hD hBD
    have ha : Stress.Fixed.Construction.Apart ![cellAt m e,cellAt m f] (32*(2*m+1)) := by
      have e₁ := cells_apart (m := m) hfar
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact e₁ | (rw [dist_comm]; exact e₁)
    have h₁ := h R 2 (32*(2*m+1)) (by omega) hR _ ha (fun i => by fin_cases i; exacts [cell_in hn he,cell_in hn hf])
      ![fun σ => |level ν m σ|^k,large ν m w] (fun i => by fin_cases i; exacts [hp,large_local ν m w])
    simp only [Fin.prod_univ_two] at h₁
    have h₂ := large_mean (k := k) ν m hw (hB.trans_eq hBD)
    have h₃ : (∫ σ, |(|level ν m σ|^k)| ∂(freeCube (32*(2*m+1))).toMeasure) ≤ D^k := by
      simp only [habs]
      exact hB.trans_eq hBD
    have he' (σ : Ω) : |item ν m e σ|^k * (if w < |item ν m f σ| then (1:ℝ) else 0) =
        |(|level ν m (StatisticalMechanics.shift (cellAt m e) σ)|^k)| * |large ν m w (StatisticalMechanics.shift (cellAt m f) σ)| := by
      have hl : 0 ≤ large ν m w (StatisticalMechanics.shift (cellAt m f) σ) := by unfold large; split <;> norm_num
      rw [habs,abs_of_nonneg hl]
      rfl
    simp only [he']
    refine h₁.trans ((mul_le_mul_of_nonneg_left (mul_le_mul h₃ h₂ (integral_nonneg fun _ => abs_nonneg _) (by positivity)) (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The mean of the contributions of one cell. -/
theorem share_mean (hν : IsFreeBoundaryState betaChi ν) (hs : Sealed ν) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1024 ≤ n →
    ∃ T : ℝ, 0 < T ∧ ∀ T₁ : ℝ, T ≤ T₁ → ∀ᶠ m : ℕ in atTop, ∀ D : ℝ, T ≤ D →
      (∫ σ, |level ν m σ|^k ∂(freeCube (32*(2*m+1))).toMeasure) ≤ D^k → ∀ e ∈ box (4*n),
        Integrable (share ν n m 512 k (T₁*D) e) (freeCube (32*((2*n+1)*(2*m+1)))).toMeasure ∧
        (∫ σ, share ν n m 512 k (T₁*D) e σ ∂(freeCube (32*((2*n+1)*(2*m+1)))).toMeasure) ≤
          (box (4*n)).card * (((box (4*n)).card:ℝ)^k * (C * (((2*n+1)*(box (4*n)).card)/T₁)^k * D^k)) + C * (((2*n+1:ℝ)^k)⁻¹ * D^k) := by
  obtain ⟨C₁,hC₁,hcell⟩ := cell_moment
  obtain ⟨C₂,hC₂,hfar⟩ := kept_far hν hs hk (L := 512) le_rfl
  let c := reachCost 512
  have hc : 0 < c := by unfold c reachCost; positivity
  refine ⟨C₁+(c^k*C₁+2*(c^k*C₂)),by positivity,fun n hn => ?_⟩
  let N : ℝ := 2*n+1
  have hN : 0 < N := by positivity
  obtain ⟨T,hT,hTm⟩ := hfar (2*n+1) (by omega) (1/N) (by positivity)
  refine ⟨T,hT,fun T₁ hT₁ => ?_⟩
  filter_upwards [hTm] with m hm D hD hd e he
  have hD₀ : 0 < D := hT.trans_le hD
  have hT₀ : 0 < T₁ := hT.trans_le hT₁
  let R := 32*((2*n+1)*(2*m+1))
  let π := freeCube R
  let P : ℝ := (box (4*n)).card
  have hP : 0 < P := Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_box_iff.mpr fun i => by simp⟩)
  let w := T₁*D/(N*P)
  have hw : 0 < w := by positivity
  let G (f : Site) (σ : Ω) := P^k * |item ν m e σ|^k * if w < |item ν m f σ| then (1:ℝ) else 0
  have li {r : ℕ} {X : Ω → ℝ} (h : Local r X) (a : Site) : Integrable (fun σ => X (StatisticalMechanics.shift a σ)) π.toMeasure := by
    obtain ⟨K,hK⟩ := h.bounded.2
    exact Integrable.of_bound (h.bounded.1.comp (continuous_shift _).measurable).aestronglyMeasurable K (.of_forall fun σ => hK _)
  have hp : Integrable (fun σ => |item ν m e σ|^k) π.toMeasure := li (level_power ν m k) (cellAt m e)
  have hG (f : Site) : Integrable (G f) π.toMeasure := by
    have h := (hp.const_mul (P^k)).mul_bdd (c := 1) (li (large_local ν m w) (cellAt m f)).aestronglyMeasurable (.of_forall fun σ => by
      rw [Real.norm_eq_abs]; unfold large; split <;> norm_num)
    exact h
  have hkint (δ : ℝ) : Integrable (fun σ => kept ν m 512 k (T₁*D) (1/N) δ (StatisticalMechanics.shift (cellAt m e) σ)) π.toMeasure :=
    li (kept_local ν m 512 k (T₁*D) (1/N) δ) _
  have hkb (δ : ℝ) (hδ : |δ| = 1) : (∫ σ, kept ν m 512 k (T₁*D) (1/N) δ (StatisticalMechanics.shift (cellAt m e) σ) ∂π.toMeasure) ≤
      C₂*((N^k)⁻¹*D^k) := by
    have h := hm D hD hd δ hδ R (by simp only [R]; exact Nat.mul_le_mul_right _ (by norm_num)) (cellAt m e) (cell_in (by omega) he)
    have hc' : ((2*n+1 : ℕ):ℝ) = N := by push_cast; rfl
    rw [hc'] at h
    refine (integral_mono (hkint δ) (li (kept_local ν m 512 k (T*D) (1/N) δ) _) fun σ => ?_).trans h
    exact kept_mono (mul_le_mul_of_nonneg_right hT₁ hD₀.le) _
  have hsum := integrable_finsetSum (box (4*n) \ around e 512) fun f _ => hG f
  have hmid := hp.const_mul ((c/N)^k)
  have hend := ((hkint 1).add (hkint (-1))).const_mul (c^k)
  refine ⟨(hsum.add hmid).add hend,?_⟩
  have hI : (∫ σ, share ν n m 512 k (T₁*D) e σ ∂π.toMeasure) = (∑ f ∈ box (4*n) \ around e 512, ∫ σ, G f σ ∂π.toMeasure) +
      (c/N)^k * (∫ σ, |item ν m e σ|^k ∂π.toMeasure) + c^k * ((∫ σ, kept ν m 512 k (T₁*D) (1/N) 1 (StatisticalMechanics.shift (cellAt m e) σ) ∂π.toMeasure) +
        ∫ σ, kept ν m 512 k (T₁*D) (1/N) (-1) (StatisticalMechanics.shift (cellAt m e) σ) ∂π.toMeasure) := by
    refine (integral_add' (hsum.add hmid) hend).trans (congrArg₂ (· + ·) ((integral_add' hsum hmid).trans (congrArg₂ (· + ·)
      (integral_finsetSum _ fun f _ => hG f) (integral_const_mul _ _))) ((integral_const_mul _ _).trans (congrArg (c^k * ·) (integral_add' (hkint 1) (hkint (-1))))))
  change (∫ σ, share ν n m 512 k (T₁*D) e σ ∂π.toMeasure) ≤ P*(P^k*((C₁+(c^k*C₁+2*(c^k*C₂)))*((N*P)/T₁)^k*D^k)) + (C₁+(c^k*C₁+2*(c^k*C₂)))*((N^k)⁻¹*D^k)
  rw [hI]
  obtain ⟨b₁,b₂⟩ := hcell ν n m k (by omega) e he (D^k) hd
  have hDw : D/w = (N*P)/T₁ := by simp only [w]; field_simp
  have hGb (f : Site) (hf : f ∈ box (4*n) \ around e 512) : (∫ σ, G f σ ∂π.toMeasure) ≤ P^k*(C₁*((N*P)/T₁)^k*D^k) := by
    obtain ⟨hf,hf'⟩ := mem_sdiff.mp hf
    rw [mem_around,not_forall] at hf'
    have h := b₂ f hf (hf'.imp fun j hj => by rw [lt_abs]; omega) w hw D hD₀ rfl
    rw [hDw] at h
    have hG' : (∫ σ, G f σ ∂π.toMeasure) = P^k * ∫ σ, |item ν m e σ|^k * (if w < |item ν m f σ| then (1:ℝ) else 0) ∂π.toMeasure := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun σ => mul_assoc _ _ _)
    rw [hG']
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (by positivity)
  have q₁ : (∑ f ∈ box (4*n) \ around e 512, ∫ σ, G f σ ∂π.toMeasure) ≤ P*(P^k*(C₁*((N*P)/T₁)^k*D^k)) := by
    refine (sum_le_sum hGb).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)
  have q₂ : (c/N)^k * (∫ σ, |item ν m e σ|^k ∂π.toMeasure) ≤ c^k*C₁*((N^k)⁻¹*D^k) := by
    refine (mul_le_mul_of_nonneg_left b₁ (by positivity)).trans_eq ?_
    rw [div_pow]
    ring
  have q₃ := mul_le_mul_of_nonneg_left (add_le_add (hkb 1 abs_one) (hkb (-1) (by rw [abs_neg,abs_one]))) (by positivity : 0 ≤ c^k)
  have q₄ : 0 ≤ P*(P^k*((c^k*C₁+2*(c^k*C₂))*((N*P)/T₁)^k*D^k)) := by positivity
  have q₅ : 0 ≤ C₁*((N^k)⁻¹*D^k) := by positivity
  linarith only [q₁,q₂,q₃,q₄,q₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
