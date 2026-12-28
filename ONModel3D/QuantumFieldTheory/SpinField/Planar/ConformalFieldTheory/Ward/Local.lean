module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.RealTime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation
import Mathlib.Tactic.FieldSimp

/-! Test the Minkowski Ward identity in an arbitrarily small spacetime
neighborhood of the origin. One dilation works for all factors of a
fixed word and for every choice of its varied slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Critical.Interaction Scaling Scaling.FirstZero.Ball Filter
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (productTest productTest_apply)
open UniqueCFT.GNS (jointDilation)
open UniqueCFT.Diamond (realTimeVariation realTimeVector)
open scoped Topology

variable {M : MomentFamily 2} {K : Kernel 2} {Δ : ℝ}
    {W : JointDistribution 2 (Fin 2)} {n : ℕ} {l : Fin n → Fin 2}

/-- The neighborhood may depend on the order and the component word.
There is no separation requirement for the real-time tests. -/
def LocalRealTime (Δ : ℝ) (w : Test 2 n →L[ℂ] ℂ) : Prop :=
  ∃ U ∈ 𝓝 (0 : Point 2), ∀ f : Fin n → RealTest,
    (∀ i, HasCompactSupport ⇑(f i)) → (∀ i, tsupport ⇑(f i) ⊆ U) →
    ∀ g : Fin n → RealTest, (∀ i x, g i x = realTimeVariation Δ (f i) x) →
      ∑ i, w (productTest (Function.update f i (g i))) = 0

private theorem shrink {U : Set (Point 2)} (hu : U ∈ 𝓝 (0 : Point 2))
    {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    ∃ r : Spacing, ∀ i, tsupport ⇑(Dilation.probe r (f i)) ⊆ U := by
  have hc : Continuous (fun p : ℝ × Point 2 => p.1 • p.2) :=
    continuous_fst.smul continuous_snd
  have hv : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ∀ y ∈ tsupport ⇑(f i), t • y ∈ U := by
    refine eventually_all.mpr fun i =>
      (hf i).isCompact.eventually_forall_of_forall_eventually fun y _ => ?_
    exact (hc.tendsto (0, y)).eventually (by simpa using hu)
  obtain ⟨t, ht, he⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨⟨t⁻¹, inv_pos.mpr ht⟩, fun i y hy => ?_⟩
  have hh : t⁻¹ • y ∈ tsupport ⇑(f i) :=
    tsupport_comp_subset_preimage ⇑(f i) (continuous_const_smul t⁻¹) hy
  simpa only [smul_inv_smul₀ ht.ne'] using he i (t⁻¹ • y) hh

private theorem vector_scale (r : ℝ) (x : Point 2) :
    realTimeVector (r • x) = r • r • realTimeVector x := by
  funext j
  simp only [realTimeVector, UniqueCFT.Diamond.minkowski, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  ring

theorem variation_scale (r : Spacing) {f g : RealTest}
    (hg : ∀ x, g x = realTimeVariation Δ f x) (x : Point 2) :
    (r.val⁻¹ • Dilation.probe r g) x = realTimeVariation Δ (Dilation.probe r f) x := by
  have hd : fderiv ℝ (Dilation.probe r f) x (realTimeVector x) =
      fderiv ℝ f (r.val • x) (r.val • realTimeVector x) :=
    DFunLike.congr_fun (((f.hasFDerivAt (Dilation.space r x)).comp x
      (Dilation.space r).hasFDerivAt).fderiv) _
  change r.val⁻¹ * g (r.val • x) = -fderiv ℝ (Dilation.probe r f) x (realTimeVector x) +
    (Δ - 3) * x 0 * f (r.val • x)
  rw [hg, realTimeVariation, vector_scale, map_smul, smul_eq_mul, hd, Pi.smul_apply, smul_eq_mul]
  have hr := r.property.ne'
  field_simp

private theorem tensor_scale (r : Spacing) (f g : Fin n → RealTest) (i : Fin n) :
    productTest (Function.update (Dilation.probe r ∘ f) i (r.val⁻¹ • Dilation.probe r (g i))) =
      (r.val⁻¹ : ℂ) • jointDilation n r.val r.property (productTest (Function.update f i (g i))) := by
  apply SchwartzMap.ext
  intro x
  rw [smul_apply, smul_eq_mul, UniqueCFT.GNS.jointDilation_apply, productTest_apply,
    productTest_apply, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun j => Function.update f i (g i) j ((r.val • x) j))
      (Finset.mem_univ i), Function.update_self, Function.update_self, smul_apply, smul_eq_mul,
    mul_left_comm r.val⁻¹]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1,
      Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rfl

/-- The dilation weight is common to the whole varied word, so the local
zero identity extends to arbitrary compact real tests. -/
theorem LocalRealTime.global (h : LocalRealTime Δ (W n l))
    (hw : IsJointWickPair M W) (hk : RepresentsSeparated M K) (hs : Similar K Δ) :
    RealTime Δ (W n l) := by
  obtain ⟨U, hu, hU⟩ := h
  intro f hf g hg
  obtain ⟨r, hr⟩ := shrink hu hf
  have hv := hU (Dilation.probe r ∘ f) (fun i => (hf i).comp_smul r.property.ne') hr
    (fun i => r.val⁻¹ • Dilation.probe r (g i)) (fun i => variation_scale r (hg i))
  simp only [tensor_scale r f g, map_smul, smul_eq_mul, ← Finset.mul_sum] at hv
  have hz := (mul_eq_zero.mp hv).resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr r.property.ne'))
  refine Eq.trans (Finset.sum_congr rfl fun i _ =>
    (wightman_dilation hw hk hs l r.property (productTest (Function.update f i (g i)))).symm) ?_
  rw [← Finset.mul_sum, hz, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
end
