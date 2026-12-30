module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ProductMeasure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The distance of two finite products of densities is at most the sum
of the distances of the factors. The reference measures need not be
finite. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw

open MeasureTheory Finset

private theorem telescope {B : Type} [Fintype B] [LinearOrder B] (a b : B → ℝ) :
    (∏ j, b j) - ∏ j, a j =
      ∑ i, ∏ j, if j = i then b j - a j else if j < i then b j else a j := by
  have h := prod_add_ordered (univ : Finset B) a fun j => b j - a j
  simp only [add_sub_cancel] at h
  rw [h,add_sub_cancel_left]
  refine sum_congr rfl fun i _ => ?_
  have hi : b i - a i = ∏ j, if j = i then b j - a j else 1 := by
    rw [prod_ite_eq' univ i fun j => b j - a j,ite_eq_left (mem_univ i)]
  rw [hi,prod_filter,prod_filter,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with h | h | h
  · simp only [h,h.ne,h.not_gt,ite_true,ite_false,one_mul,mul_one]
  · simp only [h,lt_irrefl,ite_true,ite_false,mul_one]
  · simp only [h,h.ne',h.not_gt,ite_true,ite_false,one_mul]

variable {B : Type} [Fintype B] {X : B → Type} [∀ b, MeasurableSpace (X b)]
    {ρ : ∀ b, Measure (X b)} [∀ b, SigmaFinite (ρ b)] {f g : ∀ b, X b → ℝ}

theorem product_distance (hf : ∀ b, Integrable (f b) (ρ b)) (hg : ∀ b, Integrable (g b) (ρ b))
    (h₁ : ∀ b, (∫ x, |f b x| ∂ρ b) ≤ 1) (h₂ : ∀ b, (∫ x, |g b x| ∂ρ b) ≤ 1) :
    (∫ x, |(∏ b, f b (x b)) - ∏ b, g b (x b)| ∂Measure.pi ρ) ≤
      ∑ b, ∫ x, |f b x - g b x| ∂ρ b := by
  classical
  let _ : LinearOrder B := LinearOrder.lift' (Fintype.equivFin B) (Equiv.injective _)
  let u (i j : B) (x : X j) : ℝ :=
    if j = i then f j x - g j x else if j < i then f j x else g j x
  have hu (i j : B) : Integrable (u i j) (ρ j) := by
    unfold u
    split_ifs
    · exact (hf j).sub (hg j)
    · exact hf j
    · exact hg j
  have hi (i : B) : Integrable (fun x : ∀ b, X b => ∏ j, u i j (x j)) (Measure.pi ρ) :=
    Integrable.fintype_prod_dep (hu i)
  have hb (i : B) : (∫ x, |∏ j, u i j (x j)| ∂Measure.pi ρ) ≤ ∫ x, |f i x - g i x| ∂ρ i := by
    simp_rw [abs_prod]
    rw [integral_fintype_prod_eq_prod fun j x => |u i j x|,← mul_prod_erase univ _ (mem_univ i)]
    have he : (∫ x, |u i i x| ∂ρ i) = ∫ x, |f i x - g i x| ∂ρ i := by
      simp only [u,ite_true]
    rw [he]
    refine mul_le_of_le_one_right (integral_nonneg fun _ => abs_nonneg _) ?_
    refine prod_le_one₀ (fun j _ => integral_nonneg fun _ => abs_nonneg _) fun j hj => ?_
    have hn := (mem_erase.mp hj).1
    simp only [u,hn,ite_false]
    split_ifs
    · exact h₁ j
    · exact h₂ j
  calc
    _ = ∫ x, |∑ i, ∏ j, u i j (x j)| ∂Measure.pi ρ :=
      integral_congr_ae (.of_forall fun x => congrArg abs (telescope (fun j => g j (x j)) _))
    _ ≤ ∫ x, ∑ i, |∏ j, u i j (x j)| ∂Measure.pi ρ :=
      integral_mono (integrable_finsetSum _ fun i _ => hi i).abs
        (integrable_finsetSum _ fun i _ => (hi i).abs) fun x => abs_sum_le_sum_abs _ _
    _ = ∑ i, ∫ x, |∏ j, u i j (x j)| ∂Measure.pi ρ := integral_finsetSum _ fun i _ => (hi i).abs
    _ ≤ _ := sum_le_sum fun i _ => hb i

/-- Separate the coordinates of a table with one public variable and one
row of planar vectors for every tile. The rows of all tiles may be listed
by any other set K. -/
@[expose] def separate {E I K : Type} (ι : K ≃ B × I) (p : (B → E) × (K × Fin 2 → ℝ)) (b : B) :
    E × (I × Fin 2 → ℝ) :=
  (p.1 b,fun k => p.2 (ι.symm (b,k.1),k.2))

private def bend {I K : Type} (ι : K ≃ B × I) : (K × Fin 2 → ℝ) ≃ᵐ (B → I × Fin 2 → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) ((ι.prodCongr (.refl (Fin 2))).trans
    (Equiv.prodAssoc B I (Fin 2)))).trans (MeasurableEquiv.curry B (I × Fin 2) ℝ)

omit [Fintype B] in
private theorem bend_apply {I K : Type} (ι : K ≃ B × I) (x : K × Fin 2 → ℝ) (b : B)
    (k : I × Fin 2) : bend ι x b k = x (ι.symm (b,k.1),k.2) := by
  let e := (ι.prodCongr (.refl (Fin 2))).trans (Equiv.prodAssoc B I (Fin 2))
  have h := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e x (ι.symm (b,k.1),k.2)
  have he : e (ι.symm (b,k.1),k.2) = (b,k) := by
    change ((ι (ι.symm (b,k.1))).1,(ι (ι.symm (b,k.1))).2,k.2) = _
    rw [ι.apply_symm_apply]
  rw [he] at h
  exact h

private theorem bend_preserving {I K : Type} [Fintype I] [Fintype K] (ι : K ≃ B × I) :
    MeasurePreserving (bend ι) volume (Measure.pi fun _ : B => volume) := by
  have hc : MeasurePreserving (MeasurableEquiv.curry B (I × Fin 2) ℝ).symm
      (Measure.pi fun _ : B => (volume : Measure (I × Fin 2 → ℝ))) volume := by
    refine ⟨(MeasurableEquiv.curry B (I × Fin 2) ℝ).symm.measurable,?_⟩
    refine (Measure.pi_eq (μ := fun _ : B × (I × Fin 2) => (volume : Measure ℝ)) fun s hs => ?_).symm
    rw [MeasurableEquiv.map_apply]
    have he : (MeasurableEquiv.curry B (I × Fin 2) ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun b => Set.univ.pi fun k => s (b,k) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_univ_pi,Prod.forall]
      rfl
    rw [he,Measure.pi_pi]
    simp_rw [volume_pi_pi]
    rw [Fintype.prod_prod_type]
  exact (MeasurePreserving.symm _ hc).comp (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _)

theorem separate_preserving {E I K : Type} [MeasurableSpace E] [Fintype I] [Fintype K]
    (ι : K ≃ B × I) (π : Measure E) [IsProbabilityMeasure π] :
    MeasurePreserving (separate (E := E) ι)
      ((Measure.pi fun _ : B => π).prod volume)
      (Measure.pi fun _ : B => π.prod (volume : Measure (I × Fin 2 → ℝ))) := by
  have h := MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow E
    (I × Fin 2 → ℝ) B (fun _ => π) fun _ => volume)
  have hf : separate (E := E) ι = (MeasurableEquiv.arrowProdEquivProdArrow E
      (I × Fin 2 → ℝ) B).symm ∘ Prod.map id (bend ι) := by
    funext p b
    exact Prod.ext rfl (funext fun k => (bend_apply ι p.2 b k).symm)
  rw [hf]
  exact h.comp ((MeasurePreserving.id _).prod (bend_preserving ι))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw
end
