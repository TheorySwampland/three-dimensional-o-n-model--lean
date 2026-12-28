module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Word
import UniqueCFT.Conformal.DistributionProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Removing common translations from the diamond generator

Use a bounded translation path with prescribed velocity at zero.
Its translates of any compact test have common compact support.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Filter
open ConformalFieldTheory.Ward
open Critical.Rotation (productTest productTest_apply)
open UniqueCFT.Diamond (time realTimeVariation)
open scoped ContDiff Topology

variable {W : JointDistribution 2 (Fin 2)} {n : ℕ} {l : Fin n → Fin 2} {Δ : ℝ}

theorem compact_tensor {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    HasCompactSupport ⇑(productTest f) := by
  rw [show ⇑(productTest f) = Complex.ofReal ∘ UniqueCFT.wardProduct f from
    funext (productTest_apply f)]
  exact (UniqueCFT.hasCompactSupport_wardProduct hf).comp_left Complex.ofReal_zero

/-- Common translation derivatives vanish on the whole joint test. -/
theorem translation_zero (hw : IsWightmanMultiplet W) (l : Fin n → Fin 2)
    (v : Point 2) {f : Test 2 n} (hf : HasCompactSupport ⇑f) {g : Test 2 n}
    (hg : ∀ x, HasDerivAt (fun t : ℝ => f (fun i => x i + t • v)) (g x) 0) :
    W n l g = 0 := by
  let a : Config 2 n := fun _ => v
  let u (t : ℝ) := SchwartzMap.compSubConstCLM ℂ (-(Real.sin t • a)) f
  have hu (t x) : u t x = f (x + Real.sin t • a) := by
    change f (x - -(Real.sin t • a)) = _
    rw [sub_neg_eq_add]
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Config 2 n => u p.1 p.2) := by
    simp only [hu]
    exact (f.smooth ⊤).comp (by fun_prop)
  let b := fun p : Config 2 n × ℝ => p.1 - p.2 • a
  have hk := (hf.isCompact.prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).image
    (show Continuous b by unfold b; fun_prop)
  have hsub (t) : tsupport ⇑(u t) ⊆ b '' (tsupport ⇑f ×ˢ Set.Icc (-1:ℝ) 1) := by
    refine closure_minimal ?_ hk.isClosed
    intro x hx
    rw [Function.mem_support, hu] at hx
    exact ⟨(x + Real.sin t • a, Real.sin t), ⟨subset_tsupport _ hx,
      Real.neg_one_le_sin t, Real.sin_le_one t⟩, add_sub_cancel_right _ _⟩
  have hd (x) : HasDerivAt (fun t => u t x) (g x) 0 := by
    simp only [hu]
    have ht := (show HasDerivAt (fun t : ℝ => f (x + t • a)) (g x) (Real.sin 0) by
      rw [Real.sin_zero]; exact hg x).scomp 0 (Real.hasDerivAt_sin 0)
    simpa only [Function.comp_def, Real.cos_zero, one_smul] using ht
  have hq := family_quotient (u := u) hs hk hsub hd
  have hr (t) : W n l (u t) = W n l f :=
    hw.translation n l (Real.sin t • v) f (u t) (hu t)
  have hlim := (((W n l).restrictScalars ℝ).continuous.tendsto _).comp hq
  apply tendsto_nhds_unique hlim
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)
  rw [Function.comp_apply, map_smul, map_sub]
  change (0 : ℂ) = t⁻¹ • (W n l (u t) - W n l (u 0))
  rw [hr, hr, sub_self, smul_zero]

private theorem slot (f : Fin n → RealTest) (i : Fin n) (g : RealTest) (x : Config 2 n) :
    productTest (Function.update f i g) x =
      (∏ j ∈ Finset.univ.erase i, (f j (x j) : ℂ)) * g (x i) := by
  rw [productTest_apply, Complex.ofReal_prod,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem local_of_translation (hw : IsWightmanMultiplet W) (h : UnitDiamond Δ (W n l)) :
    LocalRealTime Δ (W n l) := by
  obtain ⟨U, hu, hU⟩ := h
  refine ⟨U, hu, ?_⟩
  intro f hf hs g hg
  let b := fun i => -(1 / 2 : ℝ) • LineDeriv.lineDerivOp time (f i) - g i
  have hb (i x) : b i x = diamondVariation Δ (f i) x := by
    simp only [b, sub_apply, smul_apply, smul_eq_mul,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, hg, diamondVariation]
  have hz := hU f hf hs b hb
  let v := -(1 / 2 : ℝ) • time
  let q := ∑ i, (productTest (Function.update f i (b i)) + productTest (Function.update f i (g i)))
  have hd (x : Config 2 n) :
      HasDerivAt (fun t : ℝ => productTest f (fun i => x i + t • v)) (q x) 0 := by
    have hi (i) : HasDerivAt (fun t : ℝ => f i (x i + t • v)) (b i (x i) + g i (x i)) 0 := by
      rw [hb, diamondVariation, hg, sub_add_cancel]
      have he := ((f i).hasFDerivAt (x i + (0 : ℝ) • v)).comp_hasDerivAt 0
        (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (x i))
      simpa only [Function.comp_def, one_smul, zero_smul, add_zero, v, map_smul,
        smul_eq_mul] using he
    have hp := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t => f i (x i + t • v)) (f' := fun i => b i (x i) + g i (x i))
      fun i _ => hi i
    have he := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hp
    simp only [productTest_apply]
    apply he.congr_deriv
    simp only [q, sum_apply, add_apply, slot, Complex.ofRealCLM_apply, Complex.ofReal_sum,
      Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_add, smul_eq_mul,
      zero_smul, add_zero, mul_add]
  have he := translation_zero hw l v (compact_tensor hf) hd
  simpa only [q, map_sum, map_add, Finset.sum_add_distrib, hz, zero_add] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation
end
