module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Individual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Divergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts

/-! Test the actual stress divergence by a scalar velocity. The
angular field has continuous derivatives in the three required
directions. No smoothness of the exterior reading is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff
open Stress.Fixed.Construction.Response (integrable_weight)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Delete.Exterior.Shell (fraction fraction_pos)
open Delete.Exterior.Packing (History)

variable {ι : Type*} {U : Ultrafilter ι} {V : Ultrafilter (ℝ × ι)}
    {Z : Experiment ι} {s : Marks} {t : ℝ} {p d : ℕ} {A B C : ℝ}
    {f : Point 2 → ℝ} {G H : Fin 3 → Point 2 → ℝ}

private theorem transpose (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ∀ j, ∀ x ∈ tsupport f, ContinuousAt (G j) x)
    (hh : ∀ j, ∀ x ∈ tsupport f, ContinuousAt (H j) x)
    (hd : ∀ j, ∀ x ∈ tsupport f, HasLineDerivAt ℝ (G j) (H j x) x (axis j))
    (hz : ∀ x ∈ tsupport f, ∑ j, H j x = 0) :
    work G f = 0 := by
  have hr (j) : Integrable (fun x => H j x * f x) := integrable_weight hf.continuous hc (hh j)
  have hl (j : Fin 3) : Integrable (fun x => G j x * fderiv ℝ f x (axis j)) :=
    integrable_weight ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ _) fun x hx => hg j _ (tsupport_fderiv_apply_subset ℝ (axis j) hx)
  have he (j : Fin 3) :
      (∫ x, G j x * fderiv ℝ f x (axis j)) = -∫ x, H j x * f x :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := axis j) (f := G j) (f' := H j)
      (g := f) (g' := fun x => fderiv ℝ f x (axis j)) (hr j) (hl j)
      (integrable_weight hf.continuous hc (hg j)) (hd j)
      (fun x _ => ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _))
  have hw (x) : reaction G f x = ∑ j, G j x * fderiv ℝ f x (axis j) :=
    Finset.sum_congr rfl fun _ _ => mul_comm ..
  simp only [work,hw]
  rw [integral_finsetSum _ (fun j _ => hl j)]
  simp only [he,Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun j _ => hr j),neg_eq_zero]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  change ∑ j, H j x * f x = 0
  rw [← Finset.sum_mul]
  by_cases hx : x ∈ tsupport f
  · rw [hz x hx,zero_mul]
  rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

theorem Fits.silent (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hV : (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry (U : Filter ι))
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t)
    (hz : Z.Divergence V) : Z.Silent s t (Z.traction U s t) := by
  intro g hg hc hs
  have hI : Tendsto Prod.snd (V : Filter (ℝ × ι)) (U : Filter ι) :=
    tendsto_snd.mono_left (hV.trans curry_le_prod)
  have hp (j) := h.column_continuous hb hw hA hB hC hI
    (show Walk.Priced (V : Filter (ℝ × ι)) (Z.N ∘ Prod.snd) (Z.shifted j) from
      ⟨4,h.shift_price hb hC hV j⟩) hd hi ht
  have ho (x) (hx : x ∈ tsupport g) := (Z.open_free s t).mem_nhds (hs hx)
  have he := transpose (G := Z.field U s t) (H := Z.gradient V s t) hg hc
    (fun j x hx => (h.field_continuous hb hw hA hB hC hd hi ht j).continuousAt (ho x hx))
    (fun j x hx => (hp j).continuousAt (ho x hx))
    (fun j _ hx => h.line hb hw hA hB hC hV hd hi ht j (hs hx))
    (fun _ hx => h.divergence_sum hb hw hA hB hC hV hd hi ht (hs hx) hz)
  have he' (x) : reaction (Z.traction U s t) g x =
      Z.unit⁻¹^3 * reaction (Z.field U s t) g x := by
    rw [reaction,reaction,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [work,he',integral_const_mul]
  rw [show (∫ x, reaction (Z.field U s t) g x) = 0 from he,mul_zero]

theorem Fits.first_of_divergence (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hV : (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry (U : Filter ι))
    (hz : Z.Divergence V)
    (hf : ∀ s, History fraction s → Within shell s → ∀ t, Z.RegularTime t →
      Z.Individual U V s t) : Z.First U :=
  h.first hb hw hA hB hC hV
    (fun _ hd hi _ ht => h.silent hb hw hA hB hC hV (distinct fraction_pos hd) hi ht hz) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
