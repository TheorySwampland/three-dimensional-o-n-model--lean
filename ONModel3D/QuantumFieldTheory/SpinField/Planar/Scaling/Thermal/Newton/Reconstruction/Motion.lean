module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CommonReflection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Translation

/-! Translations, permutations, cubic symmetries and positive-time reflection
for a single limiting family. Every change of coordinates takes place
after the inner cutoff is removed at the corresponding temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint translateTest translateTest_apply
  continuous_translateTest translationSite tendsto_latticePoint_translationSite)
open scoped Topology

variable {N : ℕ+} {ν : ℕ → ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {n : ℕ}

private theorem tail (ν : ℕ → ProbabilityMeasure (SpinConfiguration N)) (a : ℕ → Spacing)
    (l : Fin n → Fin N) (v : ℕ → Test 2 n) :
    Tendsto (fun p => jointSum (ν p.1) (a p.1) (box p.2) l (v p.1) -
      ∑' z, jointTerm (ν p.1) (a p.1) l (v p.1) z) jointFilter (𝓝 0) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun U hU => ?_
  rw [jointFilter, eventually_curry_iff]
  refine Eventually.of_forall fun j => ?_
  have h := (tendsto_jointSum_tsum (ν j) (a j) l (v j)).sub (tendsto_const_nhds
    (x := ∑' z, jointTerm (ν j) (a j) l (v j) z))
  rw [sub_self] at h
  exact h hU

theorem Joint.tsum (h : Joint ν a M)
    (l : Fin n → Fin N) (f : Test 2 n) :
    Tendsto (fun p => ∑' z, jointTerm (ν p.1) (a p.1) l f z) jointFilter (𝓝 (M n l f)) := by
  simpa only [sub_zero, sub_sub_cancel] using
    (h.tendsto n l f).sub (tail ν a l (fun _ => f))

theorem Joint.moving (h : Joint ν a M)
    (l : Fin n → Fin N) {v : ℕ → Test 2 n} {g : Test 2 n} (hv : Tendsto v atTop (𝓝 g)) :
    Tendsto (fun p => ∑' z, jointTerm (ν p.1) (a p.1) l (v p.1) z) jointFilter (𝓝 (M n l g)) := by
  obtain ⟨b,hb,hb0,hbound⟩ := h.control n
  have hd : Tendsto (fun p : ℕ × ℕ => v p.1 - g) jointFilter (𝓝 0) := by
    simpa using (hv.comp jointFilter_fst).sub
      (tendsto_const_nhds (x := g))
  have hz : Tendsto (fun p => jointSum (ν p.1) (a p.1) (box p.2) l (v p.1 - g)) jointFilter (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => hbound p.1 _ l (v p.1 - g)) ?_
    simpa only [hb0, Function.comp_def] using (hb.tendsto 0).comp hd
  simp only [map_sub] at hz
  have hj := hz.add (h.tendsto n l g)
  simp only [zero_add, sub_add_cancel] at hj
  simpa only [sub_zero, sub_sub_cancel] using
    hj.sub (tail ν a l v)

/-- Exact lattice symmetries pass to full joint tests. -/
theorem Joint.reindex (h : Joint ν a M) (l : Fin n → Fin N)
    (e : Site ≃ Site)
    (he : ∀ j, MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ e) (ν j).toMeasure (ν j).toMeasure)
    (f g : Test 2 n) (hfg : ∀ b z, g (jointPoint b z) = f (jointPoint b (e ∘ z))) :
    M n l g = M n l f := by
  exact tendsto_nhds_unique_of_eventuallyEq (h.tsum l g) (h.tsum l f)
    (Eventually.of_forall fun p => tsum_jointTerm_reindex _ l e (he p.1) f g (hfg _))

theorem Joint.cubic (h : Joint ν a M)
    (l : Fin n → Fin N) (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun j i => (ε i : ℝ) * x j (π i))) :
    M n l g = M n l f := by
  let e : Site ≃ Site := {
    toFun := signedPermutation π ε
    invFun := fun x i => ε (π.symm i) * x (π.symm i)
    left_inv := by
      intro x
      funext i
      rcases hε (π.symm i) with hi | hi <;> simp [signedPermutation, hi]
    right_inv := by
      intro x
      funext i
      rcases hε i with hi | hi <;> simp [signedPermutation, hi] }
  apply h.reindex l e (fun j => (h.rows j).reflected.cubic π ε hε)
  intro b z
  rw [hfg]
  apply congrArg f
  funext j i
  simp only [jointPoint, latticePoint, Function.comp_apply, e, Equiv.coe_fn_mk,
    signedPermutation, Int.cast_mul]
  ring

theorem Joint.inversion (h : Joint ν a M)
    (l : Fin n → Fin N) (f g : Test 2 n) (hfg : ∀ x, g x = f (-x)) :
    M n l g = M n l f := by
  apply h.cubic l (Equiv.refl _) (fun _ => -1) (fun _ => Or.inr rfl)
  intro x
  rw [hfg]
  apply congrArg f
  funext j i
  simp

theorem Joint.translation (h : Joint ν a M)
    (l : Fin n → Fin N) (v : Point 2) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun j => x j + v)) : M n l g = M n l f := by
  let u (j : ℕ) := latticePoint (a j).val (translationSite (a j).val v)
  have hu : Tendsto u atTop (𝓝 v) := tendsto_latticePoint_translationSite
    (a := fun j => (a j).val) ⟨fun j => (a j).property,h.vanishing⟩ v
  have hg : translateTest v f = g := SchwartzMap.ext fun x =>
    (translateTest_apply v f x).trans (hfg x).symm
  have hv : Tendsto (fun j => translateTest (u j) f) atTop (𝓝 g) := by
    rw [← hg]
    exact ((continuous_translateTest f).tendsto v).comp hu
  exact tendsto_nhds_unique_of_eventuallyEq (h.moving l hv) (h.tsum l f)
    (Eventually.of_forall fun p =>
      tsum_jointTerm_translate (h.rows p.1).reflected.stationary (a p.1) l f (translationSite (a p.1).val v))

theorem Joint.euclidean_of_rotation (h : Joint ν a M)
    (hr : ∀ (k : ℕ) (l : Fin k → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ),
      Q.transpose * Q = 1 → Q.det = 1 → ∀ f g : Test 2 k,
      (∀ x, g x = f (fun j => Q.mulVec (x j))) → M k l g = M k l f)
    (n : ℕ) (l : Fin n → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Point 2)
    (hQ : Q.transpose * Q = 1) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun j => Q.mulVec (x j) + v)) : M n l g = M n l f := by
  let t := translateTest v f
  have hlin (x) : g x = t (fun j => Q.mulVec (x j)) := by
    simpa only [t, translateTest_apply] using hfg x
  apply Eq.trans _ (h.translation l v f t (translateTest_apply v f))
  have hd : Q.det * Q.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hQ
  rcases mul_self_eq_one_iff.mp hd with hdet | hdet
  · exact hr n l Q hQ hdet t g hlin
  let u := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) t
  have hu (x) : u x = t (-x) := rfl
  apply Eq.trans _ (h.inversion l t u hu)
  apply hr n l (-Q) (by simpa using hQ) (by norm_num [Matrix.det_neg, hdet]) u g
  intro x
  simpa only [hu, Matrix.neg_mulVec, Pi.neg_def, neg_neg] using hlin x

theorem Joint.symmetric (h : Joint ν a M)
    (n : ℕ) (l : Fin n → Fin N) (π : Equiv.Perm (Fin n)) (f g : Test 2 n)
    (he : ∀ x, g x = f (x ∘ π)) : M n l g = M n (l ∘ π) f := by
  exact tendsto_nhds_unique_of_eventuallyEq (h.tendsto _ _ _) (h.tendsto _ _ _)
    (Eventually.of_forall fun p => jointSum_permute (ν p.1) _ _ l π f g he)

theorem Joint.reality (h : Joint ν a M)
    (n : ℕ) (l : Fin n → Fin N) (f g : Test 2 n)
    (he : ∀ x, g x = starRingEnd ℂ (f (QFTInfra.OsterwalderSchraderAxiom.timeReflectionN 2 x))) :
    M n l g = starRingEnd ℂ (M n l f) := by
  exact tendsto_nhds_unique_of_eventuallyEq (h.tendsto _ _ _)
    (Complex.continuous_conj.continuousAt.tendsto.comp (h.tendsto n l f))
    (Eventually.of_forall fun p => HasCubicSymmetry.jointSum_reality
      (h.rows p.1).reflected.cubic _ _ l f g he)

theorem Joint.positive (hM : Joint ν a M) :
    JointReflectionPositive M := by
  intro k n l f hf h hh
  let q (p : ℕ × ℕ) :=
    ∑ i, ∑ j, jointSum (ν p.1) (a p.1) (box p.2) (Fin.append (l i) (l j)) (h i j)
  have hq : Tendsto q jointFilter (𝓝 (∑ i, ∑ j, M (n i+n j) (Fin.append (l i) (l j)) (h i j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hM.tendsto _ _ _
  have hp (p) : (q p).im = 0 ∧ 0 ≤ (q p).re :=
    reflected_form_nonneg (timeReflection_of_axis ((hM.rows p.1).reflected.axis 0 0))
      (hM.rows p.1).reflected.cubic _ _ k n l f hf h hh
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (Complex.continuous_im.continuousAt.tendsto.comp hq)
    tendsto_const_nhds (Eventually.of_forall fun p => (hp p).1),
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hq)
      (Eventually.of_forall fun p => (hp p).2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
