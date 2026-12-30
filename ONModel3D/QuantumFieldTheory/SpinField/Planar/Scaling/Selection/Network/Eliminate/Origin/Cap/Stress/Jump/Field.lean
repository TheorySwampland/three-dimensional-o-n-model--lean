module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Test

/-! A compactly weighted stress column is differentiable off the plane even
at the other marks, where the weight vanishes locally. Conservation identifies
its divergence with the integrand in the local translation charge. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump

open Set Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress.WardFlux Stress.WardFlux.Single
open Stress.Fixed.Construction.Response (integrable_weight)
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {y : Config 2 n}
    {g : Point 2 → ℝ} {c : Fin n → ℝ}

private theorem weight_integrable (hg : Fields G) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ i, g =ᶠ[𝓝 (y i)] fun _ => c i) :
    Integrable (fun x => ∑ i, entry G l y i 0 x * fderiv ℝ g x (Pi.single i 1)) := by
  refine integrable_finsetSum _ fun i _ => integrable_weight
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ (Pi.single i 1)) fun x hx => ?_
  refine (hg.entry_smooth l (Fin.cons_injective_iff.mpr ⟨?_,hy⟩) i 0).continuousAt
  rintro ⟨j,rfl⟩
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
  filter_upwards [(he j).eventuallyEq_nhds] with z hz
  rw [hz.fderiv_eq,fderiv_const_apply]
  rfl

theorem field_flux (hg : Fields G) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ i, g =ᶠ[𝓝 (y i)] fun _ => c i) (ho : ∀ i, y i 0 ≠ 0 → c i = 0)
    {f : ℂ → ℝ} (hf : HasCompactSupport f)
    (ht : ∀ᶠ t in 𝓝 0, ∀ z : ℂ, g ![t,z.re,z.im] = f z) :
    Tendsto (fun s => ∫ z : ℂ, f z * (entry G l y 0 0 ![-s,z.re,z.im] -
      entry G l y 0 0 ![s,z.re,z.im])) (𝓝[>] 0)
      (𝓝 (localCharge G l y (fun _ => axis 0) g)) := by
  let J (i : Fin 3) (x : Point 2) := g x * entry G l y i 0 x
  let H (x : Point 2) := ∑ i, entry G l y i 0 x * fderiv ℝ g x (Pi.single i 1)
  have hi : Integrable H := weight_integrable hg l hy hs hc he
  have alternative (x : Point 2) (hx : x 0 ≠ 0) :
      Function.Injective (Fin.cons x y) ∨ g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    by_cases h : x ∈ range y
    · obtain ⟨i,rfl⟩ := h
      exact Or.inr ((he i).trans (.of_forall fun _ => ho i hx))
    exact Or.inl (Fin.cons_injective_iff.mpr ⟨h,hy⟩)
  have vanish {x : Point 2} (h : g =ᶠ[𝓝 x] fun _ => (0 : ℝ)) (i) :
      J i =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    h.mono fun _ hz => mul_eq_zero_of_left hz _
  have hD (x : Point 2) (hx : x 0 ≠ 0) (i) : DifferentiableAt ℝ (J i) x := by
    rcases alternative x hx with h | h
    · exact (hs.differentiable (by simp) x).mul ((hg.entry_smooth l h i 0).differentiableAt (by simp))
    exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (vanish h i)
  have hdiv (x : Point 2) (hx : x 0 ≠ 0) :
      H x = ∑ i, fderiv ℝ (J i) x (Pi.single i 1) := by
    rcases alternative x hx with h | h
    · have hd (i : Fin 3) := (hg.entry_smooth l h i 0).differentiableAt (by simp)
      simp only [J,fderiv_fun_mul (hs.differentiable (by simp) x) (hd _),
        add_apply,smul_apply,smul_eq_mul,
        Finset.sum_add_distrib,← Finset.mul_sum,entry_divergence hg.stress l h 0,mul_zero,zero_add]
      rfl
    simp only [H,(vanish h _).fderiv_eq,h.fderiv_eq,fderiv_const_apply,
      zero_apply,mul_zero,Finset.sum_const_zero]
  obtain ⟨B,hB,hb⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  have small (x : Point 2) (hx : x ∈ tsupport g) (k : Fin 3) : |x k| < B + 1 :=
    (norm_le_pi_norm x k).trans_lt ((hb x hx).trans_lt (lt_add_one _))
  have hJ (i x) (hx : J i x ≠ 0) := small x (subset_tsupport g (left_ne_zero_of_mul hx))
  have hH (x) (hx : H x ≠ 0) : ∀ k, |x k| < B + 1 := by
    apply small
    by_contra hn
    have hz : fderiv ℝ g x = 0 := not_ne_iff.mp fun h => hn (support_fderiv_subset ℝ h)
    exact hx (by simp [H,hz])
  have eq : localCharge G l y (fun _ => axis 0) g = ∫ x, H x := by
    simp [localCharge,current,axis,Pi.single_apply,H]
  rw [eq]
  refine (flux_limit (add_pos hB zero_lt_one) hJ hH hD hi hdiv).congr' ?_
  have ht' : ∀ᶠ t in 𝓝 0, ∀ z : ℂ, g ![-t,z.re,z.im] = f z :=
    (show Tendsto Neg.neg (𝓝 (0 : ℝ)) (𝓝 0) by simpa using continuous_neg.tendsto (0 : ℝ)).eventually ht
  have hI (t : ℝ) (hn : t ≠ 0) (h : ∀ z : ℂ, g ![t,z.re,z.im] = f z) :
      Integrable (fun z : ℂ => J 0 ![t,z.re,z.im]) := by
    have hcont : Continuous (fun z : ℂ => J 0 ![t,z.re,z.im]) :=
      continuous_iff_continuousAt.mpr fun z =>
        (hD ![t,z.re,z.im] hn 0).continuousAt.comp
          (f := fun w : ℂ => ![t,w.re,w.im]) (continuous_slice t).continuousAt
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hf.isCompact fun z hz => subset_tsupport f ?_)
    change f z ≠ 0
    rw [← h z]
    exact left_ne_zero_of_mul hz
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds,
    ht'.filter_mono nhdsWithin_le_nhds] with s hs h₁ h₂
  have hn : s ≠ 0 := ne_of_gt hs
  rw [← integral_sub (hI _ (neg_ne_zero.mpr hn) h₂) (hI _ hn h₁)]
  exact integral_congr_ae (.of_forall fun z => by simp only [J,h₁,h₂,mul_sub])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump
end
