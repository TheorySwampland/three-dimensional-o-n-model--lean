module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Turn
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The flux of a smooth function through spheres of varying radii. The
derivative in one radius is the integral of a coordinate derivative. This is
the divergence identity behind the shortened radii in
uniform-phase-diagram/arm/conditional.md, lines 31–41. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram LayerBridge.Capacity
open PhaseDiagram.Length (pole)

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ+}

/-- The configuration with the radii `r`. -/
def scale (r : I → ℝ) (σ : I → Spin N) : I → SpinSpace N := fun i => r i • (σ i).val

omit [Fintype I] [DecidableEq I] in
theorem continuous_scale :
    Continuous fun p : (I → ℝ) × (I → Spin N) => scale p.1 p.2 :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_fst).smul
    (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd))

variable {g : (I → SpinSpace N) → ℝ} {a : Fin N}

/-- The derivative of `g` in the vector at `i`. -/
def slope (g : (I → SpinSpace N) → ℝ) (x : I → SpinSpace N) (i : I) : SpinSpace N →L[ℝ] ℝ :=
  (fderiv ℝ g x).comp (ContinuousLinearMap.single ℝ (fun _ => SpinSpace N) i)

omit [DecidableEq I] in
theorem integral_mean_zero (F : (I → Spin N) → ℝ) :
    mean (fun _ => 0) F = ∫ σ, F σ ∂prior I N := by
  simp [mean, partition]

theorem continuous_slope (hg : ContDiff ℝ 1 g) (i : I) (w : SpinSpace N) :
    Continuous fun x => slope g x i w := by
  change Continuous fun x => fderiv ℝ g x (ContinuousLinearMap.single ℝ (fun _ => SpinSpace N) i w)
  exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- One rotation of a single spin, applied to a coordinate times `g`. -/
theorem rotation_identity (hg : ContDiff ℝ 1 g) (r : I → ℝ) (i : I) {k : Fin N} (hk : a ≠ k) :
    ∫ σ, ((σ i).val a * g (scale r σ) + (σ i).val k * (r i *
      ((σ i).val a * slope g (scale r σ) i (pole k) -
        (σ i).val k * slope g (scale r σ) i (pole a))))
          ∂prior I N = 0 := by
  let q : I → ℝ := Pi.single i 1
  let D (σ : I → Spin N) (l : Fin N) : ℝ :=
    slope g (scale r σ) i (pole l)
  have hs : Continuous fun σ : I → Spin N => scale r σ :=
    continuous_scale.comp (continuous_const.prodMk continuous_id)
  have hD (l : Fin N) : Continuous fun σ => D σ l :=
    (continuous_slope hg i (pole l)).comp hs
  have hc (l : Fin N) : Continuous fun σ : I → Spin N => (σ i).val l :=
    (EuclideanSpace.proj l).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))
  have hop (v : SpinSpace N) : (generator a k).op v =
      v a • pole k - v k • pole a := by
    rw [generator, PhaseDiagram.Infrared.planeGenerator_apply]
    simp [pole, EuclideanSpace.inner_single_left]
  have hch : Changes a k q (fun σ => (σ i).val k * g (scale r σ))
      (fun σ => (σ i).val a * g (scale r σ) + (σ i).val k * (r i *
        ((σ i).val a * D σ k - (σ i).val k * D σ a))) := by
    intro t σ
    let τ := turn a k q t σ
    have h1 : HasDerivAt (fun z => (turn a k q z σ i).val k) ((τ i).val a) t := by
      have := hasDerivAt_turn_coord a k k q t σ i
      rw [hop] at this
      simpa [q, PhaseDiagram.Length.pole_apply, hk, hk.symm, τ] using this
    have h2 : HasDerivAt (fun z => scale r (turn a k q z σ))
        (Pi.single i (r i • (generator a k).op (τ i).val)) t := by
      refine hasDerivAt_pi.mpr fun l => ?_
      have := (hasDerivAt_turn a k q t σ l).fun_const_smul (r l)
      by_cases hl : l = i
      · subst hl
        simpa [q, scale] using this
      · simpa [q, scale, hl] using this
    have h3 := ((hg.differentiable one_ne_zero).differentiableAt (x := scale r τ)).hasFDerivAt
    have h4 := h1.mul (h3.comp_hasDerivAt t h2)
    refine h4.congr_deriv ?_
    change _ + _ * slope g (scale r τ) i (r i • (generator a k).op (τ i).val) = _
    rw [hop, map_smul, map_sub, map_smul, map_smul]
    rfl
  have hv := variation (H := fun _ : I → Spin N => (0:ℝ)) (D := fun _ => 0) continuous_const
    continuous_const ((hc k).mul (hg.continuous.comp hs))
    (((hc a).mul (hg.continuous.comp hs)).add ((hc k).mul (continuous_const.mul
      (((hc a).mul (hD k)).sub ((hc k).mul (hD a))))))
    (fun t σ => hasDerivAt_const t (0:ℝ)) hch
  rw [integral_mean_zero, integral_mean_zero] at hv
  simpa using hv

/-- The divergence identity on the sphere at `i`. -/
theorem sphere_identity (hg : ContDiff ℝ 1 g) (r : I → ℝ) (i : I) (a : Fin N) :
    ((N:ℕ) - 1 : ℝ) * ∫ σ, (σ i).val a * g (scale r σ) ∂prior I N +
        r i * ∫ σ, (σ i).val a * slope g (scale r σ) i (σ i).val ∂prior I N =
      r i * ∫ σ, slope g (scale r σ) i (pole a) ∂prior I N := by
  let D (σ : I → Spin N) (l : Fin N) : ℝ :=
    slope g (scale r σ) i (pole l)
  have hs : Continuous fun σ : I → Spin N => scale r σ :=
    continuous_scale.comp (continuous_const.prodMk continuous_id)
  have hD (l : Fin N) : Continuous fun σ => D σ l :=
    (continuous_slope hg i (pole l)).comp hs
  have hc (l : Fin N) : Continuous fun σ : I → Spin N => (σ i).val l :=
    (EuclideanSpace.proj l).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))
  have hgc : Continuous fun σ : I → Spin N => g (scale r σ) := hg.continuous.comp hs
  have hi {F : (I → Spin N) → ℝ} (hF : Continuous F) : Integrable F (prior I N) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  let T (k : Fin N) (σ : I → Spin N) : ℝ := (σ i).val a * g (scale r σ) + (σ i).val k * (r i *
      ((σ i).val a * D σ k - (σ i).val k * D σ a))
  have hT (k) : Continuous (T k) := ((hc a).mul hgc).add ((hc k).mul (continuous_const.mul
      (((hc a).mul (hD k)).sub ((hc k).mul (hD a)))))
  have hsum : ∑ k ∈ Finset.univ.erase a, ∫ σ, T k σ ∂prior I N = 0 :=
    Finset.sum_eq_zero fun k hk => rotation_identity hg r i (Finset.ne_of_mem_erase hk).symm
  rw [← integral_finsetSum _ fun k _ => hi (hT k)] at hsum
  have hcard : ((Finset.univ.erase a).card : ℝ) = (N:ℕ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub N.pos, Nat.cast_one]
  have hlin (σ : I → Spin N) : slope g (scale r σ) i (σ i).val =
      ∑ k, (σ i).val k * D σ k := by
    have hv : (σ i).val = ∑ k, (σ i).val k • pole k := by
      ext l
      simp [PhaseDiagram.Length.pole_apply]
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have hone (σ : I → Spin N) : ∑ k, (σ i).val k ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (σ i).val
    rw [norm_eq_of_mem_sphere, one_pow] at this
    exact this.symm
  have hpt (σ : I → Spin N) : ∑ k ∈ Finset.univ.erase a, T k σ =
      ((N:ℕ) - 1) * ((σ i).val a * g (scale r σ)) +
        r i * ((σ i).val a * slope g (scale r σ) i (σ i).val) - r i * D σ a := by
    rw [hlin]
    have e1 : ∑ k ∈ Finset.univ.erase a, T k σ =
        ((N:ℕ) - 1) * ((σ i).val a * g (scale r σ)) +
          r i * ((σ i).val a * ∑ k ∈ Finset.univ.erase a, (σ i).val k * D σ k) -
            r i * (∑ k ∈ Finset.univ.erase a, (σ i).val k ^ 2) * D σ a := by
      simp only [T, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
        Finset.mul_sum, Finset.sum_mul]
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, Finset.sum_erase_eq_sub (Finset.mem_univ a),
      Finset.sum_erase_eq_sub (Finset.mem_univ a), hone]
    ring
  simp only [hpt] at hsum
  have hd : Continuous fun σ : I → Spin N =>
      (σ i).val a * slope g (scale r σ) i (σ i).val := by
    simp only [hlin]
    exact (hc a).mul (continuous_finsetSum _ fun k _ => (hc k).mul (hD k))
  have i1 := (hi ((hc a).mul hgc)).const_mul ((N:ℕ) - 1 : ℝ)
  have i2 := (hi hd).const_mul (r i)
  have i3 := (hi (hD a)).const_mul (r i)
  have hh := (integral_sub (i1.add i2) i3).symm.trans hsum
  simp only [Pi.add_apply] at hh
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul] at hh
  exact sub_eq_zero.mp hh

theorem hasDerivAt_scale (hg : ContDiff ℝ 1 g) (r : I → ℝ) (i : I) (σ : I → Spin N) (s : ℝ) :
    HasDerivAt (fun z => g (scale (Function.update r i z) σ))
      (slope g (scale (Function.update r i s) σ) i (σ i).val) s := by
  have h : HasDerivAt (fun z => scale (Function.update r i z) σ) (Pi.single i (σ i).val) s := by
    refine hasDerivAt_pi.mpr fun l => ?_
    by_cases hl : l = i
    · subst hl
      simpa [scale] using (hasDerivAt_id s).smul_const (σ l).val
    · simpa [scale, hl] using hasDerivAt_const s (r l • (σ l).val)
  exact ((hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt s h

/-- The flux through the sphere at `i` as an integral over the smaller radii. -/
theorem flux (hN : 2 ≤ N.val) (hg : ContDiff ℝ 1 g) (r : I → ℝ) (i : I) (a : Fin N) (ρ : ℝ) :
    ρ^(N.val - 1) * ∫ σ, (σ i).val a * g (scale (Function.update r i ρ) σ) ∂prior I N =
      ∫ s in (0:ℝ)..ρ, s^(N.val - 1) *
        ∫ σ, slope g (scale (Function.update r i s) σ) i (pole a) ∂prior I N := by
  obtain ⟨n, hn⟩ : ∃ n, N.val = n + 2 := ⟨N.val - 2, by omega⟩
  have h1 : N.val - 1 = n + 1 := by omega
  have hu : Continuous fun p : ℝ × (I → Spin N) => scale (Function.update r i p.1) p.2 :=
    continuous_scale.comp ((continuous_const.update i continuous_fst).prodMk continuous_snd)
  have hc : Continuous fun σ : I → Spin N => (σ i).val a :=
    (EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))
  let P (s : ℝ) := ∫ σ, slope g (scale (Function.update r i s) σ) i (pole a) ∂prior I N
  have hP : Continuous P := by
    have := continuous_parametric_integral_of_continuous (μ := prior I N) (s := Set.univ)
      (f := fun s σ => slope g (scale (Function.update r i s) σ) i (pole a))
      ((continuous_slope hg i (pole a)).comp hu) isCompact_univ
    simpa only [Measure.restrict_univ] using this
  have hsl : Continuous fun p : ℝ × (I → Spin N) =>
      slope g (scale (Function.update r i p.1) p.2) i (p.2 i).val := by
    change Continuous fun p : ℝ × (I → Spin N) =>
      fderiv ℝ g (scale (Function.update r i p.1) p.2)
        (ContinuousLinearMap.single ℝ (fun _ => SpinSpace N) i (p.2 i).val)
    exact ((hg.continuous_fderiv one_ne_zero).comp hu).clm_apply
      ((ContinuousLinearMap.single ℝ (fun _ => SpinSpace N) i).continuous.comp
        (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)))
  have hd (s : ℝ) : HasDerivAt (fun z => z^(n+1) *
      ∫ σ, (σ i).val a * g (scale (Function.update r i z) σ) ∂prior I N) (s^(n+1) * P s) s := by
    have h2 := PhaseDiagram.Infrared.hasDerivAt_integral_compact (μ := prior I N)
      (fun z σ => (σ i).val a * g (scale (Function.update r i z) σ))
      (fun z σ => (σ i).val a * slope g (scale (Function.update r i z) σ) i (σ i).val)
      (fun z => hc.mul (hg.continuous.comp (hu.comp (continuous_const.prodMk continuous_id))))
      ((hc.comp continuous_snd).mul hsl)
      (fun z σ => (hasDerivAt_scale hg r i σ z).const_mul _) s
    refine ((hasDerivAt_pow (n+1) s).mul h2).congr_deriv ?_
    have h3 := sphere_identity hg (Function.update r i s) i a
    have hN' : ((N:ℕ):ℝ) - 1 = n + 1 := by
      rw [hn]
      push_cast
      ring
    rw [Function.update_self, hN'] at h3
    change _ + _ = s^(n+1) * P s
    have h4 : s^(n+1) * P s = s^n * (s * P s) := by ring
    rw [h4, ← h3]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (((continuous_pow (n+1)).mul hP).intervalIntegrable _ _)]
  simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
