module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Leading

/-! Descent of the ideal of all tests through a given order. The
hypothesis concerns the zero sets of equations with convergent
coefficients, so no compatibility of radicals with completion needs
to be assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

open MvPolynomial UniqueCFT.Rigidity.Approx

variable {ι : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℂ} {n : ℕ}

abbrev AnalyticDirection (ι : Type) (n : ℕ) := MvPolynomial (ι × Fin n) (convergent ι)

/-- Convergent equations cut out the same transverse zero set as the
formal equations, including at nonclosed centers. -/
def Transverse (F : ι → MvPowerSeries ι ℂ) (n : ℕ) : Prop :=
  ∃ J : Ideal (AnalyticDirection ι n),
    (J.map (map (inclusion ι))).radical = (equations F n).radical

theorem convergent_polynomial (n m : ℕ) {x : MvPowerSeries ι ℂ} (hx : Conv x) :
    ∃ p : AnalyticDirection ι n, map (inclusion ι) p = coefficientPolynomial n m x := by
  let A := (map (σ := ι × Fin n) (inclusion ι)).rangeS
  have hc {y : MvPowerSeries ι ℂ} (hy : Conv y) : C y ∈ A :=
    ⟨C ⟨y,hy⟩,map_C _ _⟩
  have hv (i : ι) (j : ℕ) : velocity n i j ∈ A := by
    unfold velocity
    split
    · exact ⟨X _,map_X _ _⟩
    exact zero_mem _
  change term C (velocity n) m x ∈ A
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    cases m with
    | zero =>
      rw [term]
      exact hc hx
    | succ m =>
      rw [term]
      exact A.mul_mem (hc (Conv.C _)) (A.sum_mem fun i _ => A.sum_mem fun j _ =>
        A.mul_mem (ih j.val j.isLt (hx.pderiv i)) (hv i _))

private def earlier (F : ι → MvPowerSeries ι ℂ) (n : ℕ) : Ideal (MvPowerSeries ι ℂ) :=
  ⨅ j < n, test F j

private theorem extension_step (hf : Transverse F n)
    (hl : ((earlier F n).comap (inclusion ι)).map (inclusion ι) = earlier F n) :
    ((through F n).comap (inclusion ι)).map (inclusion ι) = through F n := by
  classical
  obtain ⟨J,hJ⟩ := hf
  refine le_antisymm Ideal.map_comap_le fun x hx => ?_
  have h : x ∈ earlier F n := by
    simp only [earlier,through,Ideal.mem_iInf] at hx ⊢
    exact fun j hj => hx j hj.le
  rw [← hl] at h
  obtain ⟨s,hs,a,ha⟩ :=
    (Submodule.mem_span_image_iff_exists_fun (MvPowerSeries ι ℂ)
      (v := inclusion ι) (s := ((earlier F n).comap (inclusion ι) : Set (convergent ι)))).mp h
  let g (i : s) := inclusion ι i.val
  have hg (i : s) : ∀ j < n, g i ∈ test F j := by
    have hm : g i ∈ earlier F n := hs i.property
    simpa only [earlier,Ideal.mem_iInf] using hm
  change (∑ i, a i * g i) = x at ha
  choose P hp using fun i : s => convergent_polynomial n n (x := g i) i.val.property
  have criterion (c : s → MvPowerSeries ι ℂ) :
      (∑ i, c i * g i) ∈ through F n ↔
        (∑ i, C (c i) * map (inclusion ι) (P i)) ∈ (J.map (map (inclusion ι))).radical := by
    simp only [hp,hJ,through_sum_iff hg]
  rw [← ha] at hx ⊢
  apply mem_of_adic
  intro N
  obtain ⟨b,hb,ht⟩ := approximate_radical N J P a ((criterion a).mp hx)
  let y : convergent ι := ∑ i : s, b i * i.val
  have he : inclusion ι y = ∑ i, inclusion ι (b i) * g i := by
    simp only [y,g,map_sum,map_mul]
  have hy : y ∈ (through F n).comap (inclusion ι) := by
    rw [Ideal.mem_comap,he]
    exact (criterion (inclusion ι ∘ b)).mpr hb
  refine ⟨_,Ideal.mem_map_of_mem (inclusion ι) hy,?_⟩
  rw [he,← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [← sub_mul]
  exact Ideal.mul_mem_right _ _ (ht i)

theorem through_extension (hf : ∀ j ≤ n, Transverse F j) :
    ((through F n).comap (inclusion ι)).map (inclusion ι) = through F n := by
  induction n with
  | zero =>
    apply extension_step (hf 0 le_rfl)
    simp [earlier,Ideal.map_top]
  | succ n ih =>
    apply extension_step (hf _ le_rfl)
    simp only [earlier,Nat.lt_succ_iff]
    exact ih fun j hj => hf j (hj.trans (Nat.le_succ n))

theorem force_extension (hf : ∀ n, Transverse F n) :
    ((forceIdeal F).comap (inclusion ι)).map (inclusion ι) = forceIdeal F := by
  obtain ⟨N,hN⟩ := finite_order F
  rw [← hN N le_rfl]
  exact through_extension (fun j _ => hf j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
end
