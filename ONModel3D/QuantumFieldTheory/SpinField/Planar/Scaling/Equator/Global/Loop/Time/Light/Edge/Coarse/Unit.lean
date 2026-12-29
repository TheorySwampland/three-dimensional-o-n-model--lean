module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Pairing
public import UniqueCFT.Entropy.StateTrace
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse

open Filter Matrix MeasureTheory UniqueCFT.Entropy
open Equator.Plane (Bit data sample)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

private theorem weight_join (hd : Disjoint s t) (a : Row s) (z : Row t)
    (μ : ProbabilityMeasure (Bit → Bool)) : UniqueCFT.Entropy.weight μ (join hd a z) = cell μ a z := by
  rw [UniqueCFT.Entropy.weight,join,cylinder_split_symm,cell]

private theorem state_gap (μ : ProbabilityMeasure (Bit → Bool)) {u : Finset Bit} (x y : Row u) :
    localState μ u x y ≤ Real.sqrt (UniqueCFT.Entropy.weight μ x) * Real.sqrt (UniqueCFT.Entropy.weight μ y) := by
  have h : localState μ u x y ≤ reduction μ u ∅ x y :=
    ciInf_le (f := fun v : Finset Bit => reduction μ u (v \ u) x y)
      ⟨0,by rintro _ ⟨v,rfl⟩; exact reduction_nonneg μ _ _ _⟩ ∅ |>.trans_eq (by simp)
  refine h.trans_eq ?_
  simp [reduction_apply,UniqueCFT.Entropy.weight,UniqueCFT.Entropy.cylinder_empty]

private theorem sum_cell (μ : ProbabilityMeasure (Bit → Bool)) (a : Row s) (t : Finset Bit) :
    ∑ z : Row t, cell μ a z = UniqueCFT.Entropy.weight μ a :=
  sum_inter_cylinder μ _ (measurableSet_cylinder a)

private theorem norm_sum_atom (hd : Disjoint s t) (a : Row s) (c : Row t → ℝ)
    {p : Index} (hp : s ∪ t ⊆ Patch.total p) :
    ‖∑ z : Row t, (c z : ℂ) • Plane.sampleAtom p (join hd a z)‖ ^ 2 =
      ∑ z : Row t, (c z)^2 * cell (data (sample p.2.1)) a z := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),sum_inner,RCLike.re_eq_complex_re,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [inner_sum,Finset.sum_eq_single z]
  · simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      Plane.sampleAtom_self p hp,weight_join,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,pow_two]
    ring
  · intro y _ hy
    have hn : join hd a z ≠ join hd a y := fun e =>
      hy (congrArg Prod.snd ((split hd rfl).symm.injective e)).symm
    rw [inner_smul_left,inner_smul_right,Plane.sampleAtom_orthogonal p hp hn,mul_zero,mul_zero]
  · simp

private theorem sum_error (hν : IsFreeBoundaryState betaChi ν) (l : Filter ℕ)
    (hd : Disjoint s t) (a : Row s) (c : Row t → ℝ) :
    Tendsto (fun p : Index => ‖Plane.restrict ν p
      (∑ z : Row t, (c z : ℂ) • Plane.atom ν (join hd a z)) -
        ∑ z : Row t, (c z : ℂ) • Plane.sampleAtom p (join hd a z)‖)
      (mesh l) (𝓝 0) := by
  have ht := tendsto_finsetSum (Finset.univ : Finset (Row t)) fun z _ =>
    (Plane.atom_limit hν l (join hd a z)).const_mul ‖(c z : ℂ)‖
  simp only [mul_zero,Finset.sum_const_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun p => ?_) ht
  rw [map_sum,← Finset.sum_sub_distrib]
  simp only [map_smul,← smul_sub,← norm_smul]
  exact norm_sum_le _ _

set_option maxHeartbeats 1800000 in
/-- Every fixed matrix unit applied to the true wave vacuum admits a common
finite cylinder approximation on all mesh filters. -/
theorem unit_approx (hν : IsFreeBoundaryState betaChi ν) (a b : Row s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Plane.Whole ν, ∀ l : Filter ℕ, ∀ᶠ p in mesh l,
      ‖act s (Matrix.single a b 1) p (Wave.state.val p) - Plane.restrict ν p y‖ < ε := by
  obtain ⟨C,hC,hC'⟩ := coefficient_control a b hν
  let μ := data ν
  have hdε : 0 < (ε/2)^2 / (2*C) :=
    div_pos (sq_pos_of_pos (half_pos hε)) (mul_pos zero_lt_two hC)
  obtain ⟨w,hw⟩ := ((tendsto_reduction_apply μ a b).eventually_lt_const
    (lt_add_of_pos_right _ hdε)).exists
  let t := w \ s
  have hd : Disjoint s t := disjoint_sdiff_self_right
  let c := coefficient μ a b (t := t)
  let A (z : Row t) := join hd a z
  let B (z : Row t) := join hd b z
  let G (z : Row t) := Real.sqrt (cell μ a z) * Real.sqrt (cell μ b z)
  let L (z : Row t) := localState μ (s ∪ t) (A z) (B z)
  have hc (z : Row t) := hC' t hd z
  have hnorm (z : Row t) : (c z)^2 * cell μ a z = cell μ b z := by
    have h := congrArg (fun r : ℝ => r^2) (hc z).2.2
    change (c z * Real.sqrt (cell μ a z))^2 = (Real.sqrt (cell μ b z))^2 at h
    rwa [mul_pow,Real.sq_sqrt (show 0 ≤ cell μ a z from measureReal_nonneg),
      Real.sq_sqrt (show 0 ≤ cell μ b z from measureReal_nonneg)] at h
  have hprod (z : Row t) : c z * G z = cell μ b z := by
    dsimp only [G]
    rw [← mul_assoc,(hc z).2.2]
    exact Real.mul_self_sqrt (show 0 ≤ cell μ b z from measureReal_nonneg)
  have hdiff (z : Row t) : 0 ≤ G z - L z := sub_nonneg.mpr (by
    simpa only [L,A,B,G,weight_join] using state_gap μ (A z) (B z))
  have hsum : (∑ z : Row t, (G z - L z)) = reduction μ s t a b - localState μ s a b := by
    rw [Finset.sum_sub_distrib,reduction_apply,localState_marginal μ hd rfl]
    rfl
  have hb : 2 * (UniqueCFT.Entropy.weight μ b - ∑ z : Row t, c z * L z) < (ε/2)^2 := by
    have hle : (∑ z : Row t, c z * (G z - L z)) ≤ C *
        (reduction μ s t a b - localState μ s a b) := by
      rw [← hsum,Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hc z).2.1 (hdiff z)
    simp_rw [mul_sub,hprod] at hle
    rw [Finset.sum_sub_distrib,sum_cell] at hle
    have hh := (lt_div_iff₀ (mul_pos zero_lt_two hC)).mp
      (show reduction μ s t a b - localState μ s a b < (ε/2)^2/(2*C) by
        exact sub_lt_iff_lt_add'.mpr hw)
    nlinarith only [hle,hh]
  refine ⟨∑ z : Row t, (c z : ℂ) • Plane.atom ν (A z),fun l => ?_⟩
  let v (p : Index) := act s (Matrix.single a b 1) p (Wave.state.val p)
  let u (p : Index) := ∑ z : Row t, (c z : ℂ) • Plane.sampleAtom p (A z)
  have hweight : Tendsto (fun n => UniqueCFT.Entropy.weight (data (sample n)) b) atTop
      (𝓝 (UniqueCFT.Entropy.weight (data ν) b)) := by
    simpa only [UniqueCFT.Entropy.weight,Set.inter_self] using Equator.Plane.Bridge.weight_limit hν b b
  have hv : Tendsto (fun p => ‖v p‖^2) (mesh l) (𝓝 (UniqueCFT.Entropy.weight μ b)) := by
    refine (hweight.comp (volume_limit l)).congr' ?_
    filter_upwards [eventually_total hν l s] with p hp
    change UniqueCFT.Entropy.weight (data (sample p.2.1)) b =
      ‖act s (Matrix.single a b 1) p (Wave.state.val p)‖^2
    rw [act_of_subset _ hp,single_norm_sq hp a b]
  have hu : Tendsto (fun p => ‖u p‖^2) (mesh l) (𝓝 (UniqueCFT.Entropy.weight μ b)) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Row t)) fun z _ =>
      ((Equator.Plane.Bridge.weight_limit hν a z).comp (volume_limit l)).const_mul ((c z)^2)
    change Tendsto (fun p : Index => ∑ z : Row t, (c z)^2 * cell (data (sample p.2.1)) a z)
      (mesh l) (𝓝 (∑ z : Row t, (c z)^2 * cell μ a z)) at h
    simp_rw [hnorm] at h
    rw [sum_cell] at h
    exact h.congr' ((eventually_total hν l (s∪t)).mono fun p hp =>
      (norm_sum_atom hd a c hp).symm)
  have hpair : Tendsto (fun p => (⟪u p,v p⟫_ℂ).re) (mesh l)
      (𝓝 (∑ z : Row t, c z * L z)) := by
    have hm := tendsto_finsetSum (Finset.univ : Finset (Row t)) fun z _ =>
      (reduction_limit hν l (A z) (B z)).const_mul (c z)
    refine hm.congr' ?_
    filter_upwards [eventually_total hν l (s∪t)] with p hp
    change (∑ z : Row t, c z *
      reduction (data (sample p.2.1)) (s∪t) (Patch.total p \ (s∪t)) (A z) (B z)) =
      (⟪(∑ z : Row t, (c z : ℂ) • Plane.sampleAtom p (A z)),
        act s (Matrix.single a b 1) p (Wave.state.val p)⟫_ℂ).re
    rw [sum_inner,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [inner_smul_left,act_of_subset _ (Finset.subset_union_left.trans hp),single_inner hd hp,
      Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  have hn := (hu.sub (hpair.const_mul 2)).add hv
  have hn' : Tendsto (fun p => ‖u p - v p‖^2) (mesh l)
      (𝓝 (2 * (UniqueCFT.Entropy.weight μ b - ∑ z : Row t, c z * L z))) := by
    rw [show 2 * (UniqueCFT.Entropy.weight μ b - ∑ z : Row t, c z * L z) =
      UniqueCFT.Entropy.weight μ b - 2 * (∑ z : Row t, c z * L z) + UniqueCFT.Entropy.weight μ b by ring]
    exact hn.congr fun p => (norm_sub_sq (𝕜 := ℂ) _ _).symm
  filter_upwards [hn'.eventually_lt_const hb,(sum_error hν l hd a c).eventually_lt_const
    (half_pos hε)] with p hp hsmall
  have hnear := (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mp hp
  rw [norm_sub_rev] at hnear hsmall
  exact (norm_sub_le_norm_sub_add_norm_sub _ (u p) _).trans_lt
    ((add_lt_add hnear hsmall).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse
end
