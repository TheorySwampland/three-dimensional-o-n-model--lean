module

public import ONModel3D.StatisticalMechanics.LeeYang.Frame
public import ONModel3D.StatisticalMechanics.LeeYang.Zero

/-! The zero-free region of a finite graph with an arbitrary unit axis,
continuity/cone-source.md, equation (1). All real terms are added one by one
to a stable family, and the complex source is read on the tube at the end. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MeasureTheory
open PhaseDiagram (rotatePoint rotateSpin rotateSpin_measurePreserving)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {a : Fin N} {e : Spin N} {U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N}
  {V E : Type*} [Fintype V]

/-- The real source, the bonds and the penalties in rotated coordinates. -/
noncomputable def realAction [Fintype E] (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (u v : E → V)
    (e : Spin N) (J : E → ℝ) (L : E → transverse e →L[ℝ] transverse e)
    (A : V → transverse e →L[ℝ] transverse e) (p : V → transverse e) (σ : V → Spin N) : ℝ :=
  ∑ i, ⟪p i, lateral e (rotatePoint U (σ i))⟫_ℝ +
    ∑ b, (J b * axial e (rotatePoint U (σ (u b))) * axial e (rotatePoint U (σ (v b))) +
      ⟪lateral e (rotatePoint U (σ (u b))), L b (lateral e (rotatePoint U (σ (v b))))⟫_ℝ) -
    ∑ i, ⟪lateral e (rotatePoint U (σ i)), A i (lateral e (rotatePoint U (σ i)))⟫_ℝ

theorem admits_lateral (hU : U (EuclideanSpace.single a 1) = e.val) (p : V → transverse e) :
    Admits a fun σ : V → Spin N => ∑ i, ⟪p i, lateral e (rotatePoint U (σ i))⟫_ℝ := by
  convert admits_field a (fun i j => back U (p i) j) using 1
  funext σ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_back, PiLp.inner_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    back_axis hU]
  simp [mul_comm]

theorem admits_real [Fintype E] (hU : U (EuclideanSpace.single a 1) = e.val) (u v : E → V)
    {J : E → ℝ} {L : E → transverse e →L[ℝ] transverse e}
    {A : V → transverse e →L[ℝ] transverse e} (hJ : ∀ b, ‖L b‖ ≤ J b)
    (hA : ∀ i, (A i).IsPositive) (p : V → transverse e) :
    Admits a (realAction U u v e J L A p) := by
  classical
  have hb (S : Finset E) : Admits a fun σ : V → Spin N =>
      ∑ i, ⟪p i, lateral e (rotatePoint U (σ i))⟫_ℝ +
        ∑ b ∈ S, (J b * axial e (rotatePoint U (σ (u b))) *
          axial e (rotatePoint U (σ (v b))) +
            ⟪lateral e (rotatePoint U (σ (u b))), L b (lateral e (rotatePoint U (σ (v b))))⟫_ℝ) := by
    induction S using Finset.induction_on with
    | empty => simpa using admits_lateral hU p
    | @insert b S hb ih =>
      convert ih.bond hU (u b) (v b) (hJ b) using 1
      funext σ
      rw [Finset.sum_insert hb]
      ring
  have hi (S : Finset V) : Admits a fun σ : V → Spin N =>
      ∑ i, ⟪p i, lateral e (rotatePoint U (σ i))⟫_ℝ +
        ∑ b, (J b * axial e (rotatePoint U (σ (u b))) *
          axial e (rotatePoint U (σ (v b))) +
            ⟪lateral e (rotatePoint U (σ (u b))), L b (lateral e (rotatePoint U (σ (v b))))⟫_ℝ) -
        ∑ i ∈ S, ⟪lateral e (rotatePoint U (σ i)), A i (lateral e (rotatePoint U (σ i)))⟫_ℝ := by
    induction S using Finset.induction_on with
    | empty => simpa using hb Finset.univ
    | @insert i S hi ih =>
      convert ih.penalty hU i (hA i) using 1
      funext σ
      rw [Finset.sum_insert hi]
      ring
  exact hi Finset.univ

omit [Fintype V] in
theorem source_mem_future (hU : U (EuclideanSpace.single a 1) = e.val) {s : V → ℝ}
    {q : V → transverse e} (h : ∀ i, ‖q i‖ < s i) :
    beam s a + vectors (fun i => back U (q i)) ∈ future V a := by
  refine ⟨by simp, fun i => ?_⟩
  have ha : (beam s a + vectors fun i => back U (q i)) (some (i,a)) = s i := by
    simp [beam_some, back_axis hU]
  have hj : ∑ j ∈ Finset.univ.erase a,
      ((beam s a + vectors fun i => back U (q i)) (some (i,j)))^2 = ‖q i‖^2 := by
    rw [← norm_back (U := U), ← sum_erase_sq (back_axis hU (q i))]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [beam_some, (Finset.mem_erase.mp hj).1]
  rw [ha, hj]
  exact ⟨(norm_nonneg _).trans_lt (h i), pow_lt_pow_left₀ (h i) (norm_nonneg _) two_ne_zero⟩

/-- Rotate every spin and write the complex source through its two real directions. -/
theorem partitionFunction_rotate [Fintype E] (hU : U (EuclideanSpace.single a 1) = e.val)
    (u v : E → V) (J : E → ℝ) (L : E → transverse e →L[ℝ] transverse e)
    (A : V → transverse e →L[ℝ] transverse e) (h : V → ℂ) (p q : V → transverse e) :
    partitionFunction u v e J L A h p q =
      ∫ σ, Complex.exp (signal a (beam (fun i => -(h i).im) a) σ + Complex.I *
        signal a (beam (fun i => (h i).re) a + vectors (fun i => back U (q i))) σ +
          (realAction U u v e J L A p σ : ℂ)) ∂prior V N := by
  let T : (V → Spin N) ≃ₜ (V → Spin N) := Homeomorph.piCongrRight fun _ => rotateSpin U
  have hT : MeasurePreserving T (prior V N) (prior V N) :=
    measurePreserving_pi (fun _ : V => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => rotateSpin U) fun _ => rotateSpin_measurePreserving U
  refine (hT.integral_comp T.measurableEmbedding _).symm.trans
    (integral_congr_ae (Eventually.of_forall fun σ => ?_))
  have hx (i : V) : ⟪e.val, (T σ i).val⟫_ℝ = (σ i).val a := axial_rotate hU (σ i)
  have hy (i : V) : (transverse e).orthogonalProjectionOnto (T σ i).val =
      lateral e (rotatePoint U (σ i)) := rfl
  dsimp only
  simp only [hx, hy, signal_add, signal_axis, signal_vectors (fun i => back_axis hU (q i)),
    inner_back, realAction, axial_rotate hU]
  congr 1
  have hh (i : V) : h i * ((σ i).val a : ℂ) =
      ((h i).re * (σ i).val a : ℝ) + Complex.I * ((h i).im * (σ i).val a : ℝ) := by
    conv_lhs => rw [← Complex.re_add_im (h i)]
    push_cast
    ring
  simp only [hh, Finset.sum_add_distrib, Finset.sum_sub_distrib, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_sum, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg,
    ← Finset.mul_sum]
  linear_combination (∑ i, (((h i).re * (σ i).val a : ℝ) : ℂ)) * Complex.I_sq

/-- The partition function has no zeros in the sitewise open cone, including
when a transverse bond norm equals the axial coupling. -/
theorem partition_ne_zero (N : ℕ+) (hN : 2 ≤ N.val)
    {V E : Type*} [Fintype V] [Fintype E] (u v : E → V) (hne : ∀ b, u b ≠ v b)
    (e : Spin N) (J : E → ℝ) (L : E → transverse e →L[ℝ] transverse e)
    (A : V → transverse e →L[ℝ] transverse e)
    (hJ : ∀ b, ‖L b‖ ≤ J b) (hA : ∀ i, (A i).IsPositive)
    (h : V → ℂ) (p q : V → transverse e) (hcone : ∀ i, ‖q i‖ < (h i).re) :
    partitionFunction u v e J L A h p q ≠ 0 := by
  -- The argument also covers one component and bonds with equal endpoints.
  have _ := hN
  have _ := hne
  let a : Fin N := ⟨0, N.pos⟩
  let w : SpinSpace N := EuclideanSpace.single a 1
  have hw : ‖w‖ = ‖e.val‖ := by simp [w, norm_eq_of_mem_sphere e]
  have hU : (ℝ ∙ (w - e.val))ᗮ.reflection w = e.val := Submodule.reflection_sub hw
  rw [partitionFunction_rotate hU]
  exact (admits_real hU u v hJ hA p).ne_zero (source_mem_future hU hcone) (beam_none _ _)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
