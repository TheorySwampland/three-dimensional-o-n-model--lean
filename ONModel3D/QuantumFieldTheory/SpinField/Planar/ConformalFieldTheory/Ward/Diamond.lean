module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Local

/-! The unit diamond generator combines a time translation and a special
conformal transformation. Evaluate the same identity at two test scales
inside one neighborhood to cancel the translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Critical.Interaction Scaling Scaling.FirstZero.Ball Filter
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (productTest productTest_apply)
open UniqueCFT.Diamond (time realTimeVariation)
open scoped Topology

variable {M : MomentFamily 2} {K : Kernel 2} {Δ : ℝ}
    {W : JointDistribution 2 (Fin 2)} {n : ℕ} {l : Fin n → Fin 2}

/-- Transpose of the unit diamond generator on one scalar window. -/
def diamondVariation (Δ : ℝ) (f : RealTest) (x : Point 2) : ℝ :=
  -(1 / 2 : ℝ) * fderiv ℝ f x time - realTimeVariation Δ f x

/-- A single diamond and a single generator, tested locally on one word. -/
def UnitDiamond (Δ : ℝ) (w : Test 2 n →L[ℂ] ℂ) : Prop :=
  ∃ U ∈ 𝓝 (0 : Point 2), ∀ f : Fin n → RealTest,
    (∀ i, HasCompactSupport ⇑(f i)) → (∀ i, tsupport ⇑(f i) ⊆ U) →
    ∀ h : Fin n → RealTest, (∀ i x, h i x = diamondVariation Δ (f i) x) →
      ∑ i, w (productTest (Function.update f i (h i))) = 0

private def two : Spacing := ⟨2, two_pos⟩

private theorem diamond_twice {f g h : RealTest}
    (hg : ∀ x, g x = realTimeVariation Δ f x) (hh : ∀ x, h x = diamondVariation Δ f x)
    (x : Point 2) :
    Dilation.probe two ((2 : ℝ) • h + (3 / 2 : ℝ) • g) x =
      diamondVariation Δ (Dilation.probe two f) x := by
  have hd : fderiv ℝ (Dilation.probe two f) x time =
      fderiv ℝ f ((2 : ℝ) • x) ((2 : ℝ) • time) :=
    DFunLike.congr_fun (((f.hasFDerivAt (Dilation.space two x)).comp x
      (Dilation.space two).hasFDerivAt).fderiv) _
  rw [diamondVariation, ← variation_scale two hg, hd, map_smul, smul_eq_mul]
  change 2 * h ((2 : ℝ) • x) + (3/2) * g ((2 : ℝ) • x) =
    -(1/2) * (2 * fderiv ℝ f ((2 : ℝ) • x) time) - 2⁻¹ * g ((2 : ℝ) • x)
  rw [hh, diamondVariation, hg]
  ring

private theorem slot (f : Fin n → RealTest) (i : Fin n) (g : RealTest) (x : Config 2 n) :
    productTest (Function.update f i g) x =
      (∏ j ∈ Finset.univ.erase i, (f j (x j) : ℂ)) * g (x i) := by
  rw [productTest_apply, Complex.ofReal_prod,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem slot_combination (f : Fin n → RealTest) (i : Fin n) (g h : RealTest) :
    productTest (Function.update f i ((2 : ℝ) • h + (3/2 : ℝ) • g)) =
      (2 : ℂ) • productTest (Function.update f i h) +
        (3/2 : ℂ) • productTest (Function.update f i g) := by
  apply SchwartzMap.ext
  intro x
  simp only [add_apply, smul_apply, smul_eq_mul, slot]
  push_cast
  ring

private theorem sum_dilation (hw : IsJointWickPair M W) (hk : RepresentsSeparated M K)
    (hs : Similar K Δ) (l : Fin n → Fin 2) (r : Spacing) (f g : Fin n → RealTest) :
    ∑ i, W n l (productTest (Function.update f i (g i))) =
      UniqueCFT.GNS.jointWeight Δ r.val n *
        ∑ i, W n l (productTest (Function.update (Dilation.probe r ∘ f) i
          (Dilation.probe r (g i)))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← wightman_dilation hw hk hs l r.property]
  congr 2
  apply SchwartzMap.ext
  intro x
  rw [UniqueCFT.GNS.jointDilation_apply, slot, slot]
  rfl

/-- At twice the test scale the translation term doubles and the special
conformal term halves. Their two linear combinations determine the latter. -/
theorem UnitDiamond.localRealTime (h : UnitDiamond Δ (W n l))
    (hw : IsJointWickPair M W) (hk : RepresentsSeparated M K) (hs : Similar K Δ) :
    LocalRealTime Δ (W n l) := by
  obtain ⟨U, hu, hU⟩ := h
  have hu' : (fun x : Point 2 => (2 : ℝ)⁻¹ • x) ⁻¹' U ∈ 𝓝 0 :=
    (continuous_const_smul (2 : ℝ)⁻¹).continuousAt.preimage_mem_nhds (by simpa using hu)
  refine ⟨_, inter_mem hu hu', ?_⟩
  intro f hf hfU g hg
  let b := fun i => -(1 / 2 : ℝ) • LineDeriv.lineDerivOp time (f i) - g i
  have hb (i x) : b i x = diamondVariation Δ (f i) x := by
    simp only [b, sub_apply, smul_apply, smul_eq_mul,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, hg, diamondVariation]
  have hz := hU f hf (fun i y hy => (hfU i hy).1) b hb
  have hsub (i) : tsupport ⇑(Dilation.probe two (f i)) ⊆ U := by
    intro x hx
    have ht : (2 : ℝ) • x ∈ tsupport ⇑(f i) :=
      tsupport_comp_subset_preimage ⇑(f i) (continuous_const_smul (2 : ℝ)) hx
    have htx : (2 : ℝ)⁻¹ • (2 : ℝ) • x ∈ U := (hfU i ht).2
    rwa [inv_smul_smul₀ two_pos.ne'] at htx
  let a := fun i => (2 : ℝ) • b i + (3/2 : ℝ) • g i
  have hz' : ∑ i, W n l (productTest (Function.update f i (a i))) = 0 := by
    rw [sum_dilation hw hk hs l two]
    exact mul_eq_zero_of_right _ (hU _ (fun i => (hf i).comp_smul two.property.ne') hsub
      (Dilation.probe two ∘ a) fun i => diamond_twice (hg i) (hb i))
  simp only [a, slot_combination, map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hz, mul_zero, zero_add] at hz'
  exact (mul_eq_zero.mp hz').resolve_left (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
end
