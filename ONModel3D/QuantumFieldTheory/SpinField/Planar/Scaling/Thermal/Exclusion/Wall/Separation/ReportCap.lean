module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ReportBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Weighted

/-! Truncate the distant factor and use only a first-moment
magnetic approximation of the inner marginal of this report.
The normalizing constants may vary with the lattice point. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : Sheet h l j t I} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}
  {H J K : ι → Set Site}
  {c : ι → ℝ} {U : ι → Reading}

open ProbabilityTheory
open scoped ProbabilityTheory

def InnerDensity (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (L : ι → Set Site) (c : ι → ℝ) (U : ι → Reading) : Prop :=
  ∀ ε > (0:ℝ), ∃ A > (0:ℝ), ∃ X : Channel h l j t L,
    ∀ᶠ i in l, loss vacuum (fun σ => c i * predictOld (L i) (U i) σ)
      (fun σ => A * X.read i σ) < ε

private theorem scaled_loss {L B K : Set Site} {X Y : Reading} (hk : L ∩ B = K)
    (hx : Valid X) (hy : Valid Y) (hd : DependsOn X L) (he : DependsOn Y L) (a b : ℝ) :
    loss (replaced B K) (fun σ => a*X σ) (fun σ => b*Y σ) =
      loss vacuum (fun σ => a*X σ) (fun σ => b*Y σ) := by
  let Z := fun σ => |a*X σ-b*Y σ|
  have hz : Measurable Z := ((measurable_const.mul hx.1).sub (measurable_const.mul hy.1)).abs
  have hs : DependsOn Z L := fun _ _ h => congrArg₂ (fun x y => |a*x-b*y|) (hd h) (he h)
  have hi : Integrable (Z ∘ Prod.snd) (jointDraw K) := by
    refine .of_bound (hz.comp measurable_snd).aestronglyMeasurable (|a|+|b|)
      (.of_forall fun z => ?_)
    rw [Function.comp_apply,Real.norm_of_nonneg (abs_nonneg _)]
    refine (abs_sub ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx.abs _)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hy.abs _)
  change (∫ σ, Z σ ∂replaced B K) = ∫ σ, Z σ ∂vacuum
  rw [replaced,integral_map (paste_measurable B).aemeasurable hz.aestronglyMeasurable]
  refine (integral_congr_ae (pasted_right hk.le hs)).trans ?_
  rw [← redraw_stationary K]
  exact (Measure.integral_compProd hi).trans
    (Kernel.integral_comp (a := ()) (κ := Kernel.const Unit vacuum) (η := redraw K)
      (f := Z) (by
        change Integrable Z (redraw K ∘ₘ vacuum)
        rw [redraw_stationary]
        exact (((hx.int vacuum).const_mul a).sub ((hy.int vacuum).const_mul b)).abs)).symm

variable [∀ i, IsProbabilityMeasure (η i)]

theorem InnerDensity.cap (hs : InnerDensity h l j t L c U) (hu : ∀ i, Valid (U i))
    (hv : ∀ᶠ i in l, Subdensity (η i) (c i) (U i))
    (hk : ∀ᶠ i in l, L i ∩ B i = K i) (hd : Dominates l B (fun _ => vacuum) η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A > (0:ℝ), ∃ (X : Channel h l j t L) (Y : ι → Reading), (∀ i, Valid (Y i)) ∧
      (∀ᶠ i in l, DependsOn (Y i) (B i)) ∧ ∀ᶠ i in l, ∀ Z : Reading, Valid Z →
        |c i * (∫ σ, report (L i) (B i) (K i) (U i) Z σ ∂vacuum) -
          A * (∫ σ, X.read i σ * Y i σ * Z σ ∂replaced (B i) (K i))| < ε := by
  let a := ε/3
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ,hδ,he⟩ := hd _ ha
  let d := 2/δ/a
  have ht : 0 < d := by unfold d; positivity
  obtain ⟨A,hA,X,hX⟩ := hs _ (div_pos ha ht)
  let Y := fun i => remoteFactor (L i) (B i) (K i) d (U i)
  have hy (i) : Valid (Y i) := remote_valid _ _ _ ht (hu i)
  refine ⟨_,mul_pos ht hA,X,Y,hy,hk.mono fun _ hi => remote_on hi _ _,?_⟩
  filter_upwards [he,hv,hk,hX,X.support] with i hi hi' hk' hh hx Z hz
  let T := above (a*d) (c i) (predictOld (B i) (U i))
  have hT : (∫ σ, T σ ∂η i) < a := by
    refine hi T (above_valid _ _ (predictOld_valid _ (hu i)))
      (above_on _ _ (predictOld_on _ _)) ((mul_lt_mul_iff_right₀ (mul_pos ha ht)).mp ?_)
    have hh' : a*d*δ = 2 := by unfold d; field_simp
    exact (above_rare hi' (B i) (a*d)).trans_lt (by rw [hh']; norm_num)
  have h₁ := (report_bound hk' hi' hz ha ht).trans_lt (add_lt_add_right hT a)
  have h₂ := scaled_loss hk' (predictOld_valid _ (hu i)) (X.valid i)
    (predictOld_on _ _) hx (c i) A
  have h₃ := (test_loss (((predictOld_valid (L i) (hu i)).int
      (replaced (B i) (K i))).const_mul (c i)) (((X.valid i).int _).const_mul A)
    ((hy i).mul hz)).trans_lt (h₂.trans_lt hh)
  have h₄ := (lt_div_iff₀' ht).mp h₃
  rw [← abs_of_pos ht,← abs_mul,mul_sub] at h₄
  have hh' : d * (∫ σ, A * X.read i σ * (Y i σ * Z σ) ∂replaced (B i) (K i)) =
      d*A * (∫ σ, X.read i σ * Y i σ * Z σ ∂replaced (B i) (K i)) := by
    simp_rw [mul_assoc,integral_const_mul]
  rw [← hh']
  exact (abs_sub_le ..).trans_lt ((add_lt_add h₁ h₄).trans_eq (by unfold a; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
