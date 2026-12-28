module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Move

/-! One hole in an angular wall. Keep the original spins on the
remainder H, draw the complementary part from the vacuum given the
control ring J. Reading the old hole from the new sample predicts
it from H alone. This holds at every lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory ProbabilityTheory StatisticalMechanics
open CenterPlane (observed observed_le dependsOn_of_observed measurable_observed)
open scoped ProbabilityTheory

variable {H J : Set Site} {X Y T : Reading}

def redraw (H : Set Site) : Kernel Spin Spin :=
  (condExpKernel vacuum (observed 2 H)).comap id (measurable_id'' (observed_le _ _))

instance (H : Set Site) : IsMarkovKernel (redraw H) := by unfold redraw; infer_instance

theorem redraw_on (H : Set Site) : DependsOn (fun σ => redraw H σ) H := by
  intro σ τ he
  refine Measure.ext fun E hE => ?_
  have hm : Measurable[observed 2 H] fun σ => redraw H σ E := measurable_condExpKernel hE
  exact dependsOn_of_observed hm he

def predictOld (H : Set Site) (X : Reading) (σ : Spin) := ∫ τ, X τ ∂redraw H σ

theorem predictOld_on (H : Set Site) (X : Reading) : DependsOn (predictOld H X) H :=
  fun _ _ he => congrArg (fun μ => ∫ τ, X τ ∂μ) (redraw_on H he)

theorem predictOld_eq (H : Set Site) (hx : Valid X) :
    vacuum[X | observed 2 H] =ᵐ[vacuum] predictOld H X :=
  condExp_ae_eq_integral_condExpKernel (observed_le _ _) (hx.int _)

theorem predictOld_valid (H : Set Site) (hx : Valid X) : Valid (predictOld H X) := by
  refine ⟨hx.1.stronglyMeasurable.integral_kernel.measurable,fun σ => ?_⟩
  refine ⟨integral_nonneg fun τ => (hx.2 τ).1,?_⟩
  have h := integral_mono (hx.int (redraw H σ)) (integrable_const (1:ℝ)) fun τ => (hx.2 τ).2
  simpa [predictOld] using h

def paste (H : Set Site) (z : Spin × Spin) : Spin := keep H z.2 z.1

theorem paste_measurable (H : Set Site) : Measurable (paste H) := by
  classical
  refine Measurable.of_eval fun x => ?_
  by_cases h : x ∈ H
  · simp only [paste,keep_mem _ _ h]
    exact (measurable_pi_apply x).comp measurable_fst
  · simp [paste,keep,h]
    exact (measurable_pi_apply x).comp measurable_snd

theorem paste_left (H : Set Site) {Y : Reading} (hy : DependsOn Y H) (z : Spin × Spin) :
    Y (paste H z) = Y z.1 := hy fun _ h => keep_mem _ _ h

def jointDraw (J : Set Site) := vacuum ⊗ₘ redraw J

def replaced (H J : Set Site) := (jointDraw J).map (paste H)

instance (J : Set Site) : IsProbabilityMeasure (jointDraw J) := by
  unfold jointDraw; infer_instance

instance (H J : Set Site) : IsProbabilityMeasure (replaced H J) := by
  unfold replaced; infer_instance

def average (H J : Set Site) (T : Reading) (σ : Spin) :=
  ∫ τ, T (paste H (σ,τ)) ∂redraw J σ

theorem average_measurable (H J : Set Site) (ht : Measurable T) :
    Measurable (average H J T) :=
  (ht.comp (paste_measurable H)).stronglyMeasurable.integral_kernel_prod_right'.measurable

theorem average_on (hj : J ⊆ H) (T : Reading) : DependsOn (average H J T) H := by
  intro σ τ he
  have hk := (redraw_on J).mono hj he
  unfold average
  rw [hk]
  exact integral_congr_ae (.of_forall fun η => congrArg T (dependsOn_keep H η he))

theorem average_bound (H J : Set Site) (hb : ∀ σ, |T σ| ≤ 1) (σ : Spin) :
    ‖average H J T σ‖ ≤ 1 := by
  have hi := norm_integral_le_of_norm_le_const (μ := redraw J σ)
    (f := fun τ => T (paste H (σ,τ))) (C := 1)
    (.of_forall fun τ => by rw [Real.norm_eq_abs]; exact hb _)
  simpa [average] using hi

private theorem product_int (H J : Set Site) (hx : Valid X) (ht : Measurable T)
    (hb : ∀ σ, |T σ| ≤ 1) :
    Integrable (fun z => X z.1 * T (paste H z)) (jointDraw J) := by
  apply Integrable.of_bound ((hx.1.comp measurable_fst).mul (ht.comp
    (paste_measurable H))).aestronglyMeasurable 1
  refine .of_forall fun z => ?_
  change ‖X z.1 * T (paste H z)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hx.abs _)

private theorem average_product (H J : Set Site) (hx : Valid X) (ht : Measurable T)
    (hb : ∀ σ, |T σ| ≤ 1) :
    (∫ z, X z.1 * T (paste H z) ∂jointDraw J) =
      ∫ σ, X σ * average H J T σ ∂vacuum := by
  refine (Measure.integral_compProd (product_int H J hx ht hb)).trans ?_
  exact integral_congr_ae (.of_forall fun σ => integral_const_mul (μ := redraw J σ)
    (X σ) (fun τ => T (paste H (σ,τ))))

/-- Any bounded test of the resampled wall can be paired against
the old patch via just its vacuum prediction on H. -/
theorem pairing (hj : J ⊆ H) (hx : Valid X) (ht : Measurable T) (hb : ∀ σ, |T σ| ≤ 1) :
    (∫ z, X z.1 * T (paste H z) ∂jointDraw J) =
      ∫ z, predictOld H X z.1 * T (paste H z) ∂jointDraw J := by
  rw [average_product H J hx ht hb,average_product H J (predictOld_valid H hx) ht hb]
  have hm := average_measurable H J ht
  have hi := (hx.int vacuum).mul_bdd hm.aestronglyMeasurable
    (.of_forall (average_bound H J hb))
  rw [Stiffness.Markov.integral_mul_condExp (hx.int vacuum)
    (measurable_observed hm (average_on hj _)).stronglyMeasurable hi]
  exact integral_congr_ae ((predictOld_eq H hx).mono fun _ he => congrArg (· * _) he)

def defect (H J : Set Site) (X Y : Reading) :=
  ∫ z, |Y (paste H z) - X z.1| ∂jointDraw J

private def side (x y : ℝ) := if y ≤ x then (1:ℝ) else -1

private theorem test_le (a b x : ℝ) :
    |a-b| ≤ |a-x| + (x * side a b - b * side a b) := by
  unfold side
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [le_abs_self (a-x)]
  · rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    linarith only [neg_le_abs (a-x)]

theorem loss_le_defect (hj : J ⊆ H) (hx : Valid X) (hy : Valid Y) :
    loss (replaced H J) Y (predictOld H X) ≤ defect H J X Y := by
  let B := predictOld H X
  have hB := predictOld_valid H hx
  let T : Reading := fun σ => side (Y σ) (B σ)
  have ht : Measurable T :=
    Measurable.ite (measurableSet_le hB.1 hy.1) measurable_const measurable_const
  have hb (σ : Spin) : |T σ| ≤ 1 := by unfold T side; split <;> norm_num
  let Z := fun z => |Y (paste H z) - X z.1|
  have hz : Integrable Z (jointDraw J) := by
    refine Integrable.of_bound (((hy.1.comp (paste_measurable H)).sub
      (hx.1.comp measurable_fst)).abs.aestronglyMeasurable) 1 (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_le.mpr ⟨by linarith only [(hy.2 (paste H z)).1,(hx.2 z.1).2],
      by linarith only [(hy.2 (paste H z)).2,(hx.2 z.1).1]⟩
  have h₁ := product_int H J hx ht hb
  have h₂ := product_int H J hB ht hb
  have hu := hy.gap hB
  have hi := (hu.int (replaced H J)).comp_measurable (paste_measurable H)
  have he := integral_mono hi (hz.add (h₁.sub' h₂)) (fun z => by
    change |Y (paste H z) - predictOld H X (paste H z)| ≤
      |Y (paste H z) - X z.1| + (X z.1 * T (paste H z) - B z.1 * T (paste H z))
    have h₀ := paste_left H (predictOld_on H X) z
    have hT : T (paste H z) = side (Y (paste H z)) (B z.1) :=
      congrArg (side (Y (paste H z))) h₀
    rw [hT,h₀]
    exact test_le (Y (paste H z)) (B z.1) (X z.1))
  rw [integral_add' hz (h₁.sub' h₂),integral_sub h₁ h₂,pairing hj hx ht hb,sub_self,add_zero] at he
  rw [loss,replaced,integral_map (paste_measurable H).aemeasurable hu.1.aestronglyMeasurable]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
