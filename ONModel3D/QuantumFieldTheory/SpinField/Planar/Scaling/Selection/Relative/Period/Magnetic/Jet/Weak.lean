module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Relation

/-! Two representative germs have the same pairing with a moving
linear test if the weighted scalar coefficients coincide. For a test
on a centered input the unpaired center contributes no difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ

open MvPowerSeries IsLocalRing Filter
open Network.Flow (analytic_apply)
open scoped Topology

variable {ι Ω X R : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [CommRing R] [Algebra ℝ R] {N : ℕ} {φ : MvPowerSeries ι ℝ →ₐ[ℝ] R}
    {u v : (ι → ℝ) → X} {C : Ω → X →L[ℝ] ℝ} {r : R} {o : X}
    {L : (ι → ℝ) → X →L[ℝ] ℝ}

theorem moving_one (hC : ∀ x, (∀ c, C c x = 0) → x = 0)
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(N+1) ≤ RingHom.ker φ.toRingHom)
    (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0)
    (h : ∀ c, φ (formal (C c ∘ u)) * r = φ (formal (C c ∘ v)) * r)
    (hL : AnalyticAt ℝ L 0) :
    φ (formal (fun x => L x (u x))) * r = φ (formal (fun x => L x (v x))) * r := by
  simpa only [Fintype.sum_unique] using moving_eq (v := fun _ : Unit => r)
    (w := fun _ : Unit => r) (g := fun _ => u) (p := fun _ => v)
    hC hφ (fun _ => hu) (fun _ => hv) (by simpa only [Fintype.sum_unique] using h) hL

theorem moving_shift (hC : ∀ x, (∀ c, C c x = 0) → x = 0)
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(N+1) ≤ RingHom.ker φ.toRingHom)
    (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0)
    (h : ∀ c, φ (formal (C c ∘ u)) * r = φ (formal (C c ∘ v)) * r)
    (hL : AnalyticAt ℝ L 0) (o : X) :
    φ (formal (fun x => L x (u x - o))) * r =
      φ (formal (fun x => L x (v x - o))) * r := by
  have ho : AnalyticAt ℝ (fun x => L x o) 0 := analytic_apply hL analyticAt_const
  simp only [map_sub]
  rw [formal_sub (analytic_apply hL hu) ho,formal_sub (analytic_apply hL hv) ho,
    map_sub,map_sub,sub_mul,sub_mul,moving_one hC hφ hu hv h hL]

omit [CompleteSpace X] in
theorem moving_apply {G : (ι → ℝ) → X →L[ℝ] ℝ}
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(N+1) ≤ RingHom.ker φ.toRingHom)
    (hL : AnalyticAt ℝ L 0) (hG : AnalyticAt ℝ G 0)
    (h : ∀ a, φ (formal (fun x => L x a)) * r = φ (formal (fun x => G x a)) * r)
    (hu : AnalyticAt ℝ u 0) :
    φ (formal (fun x => L x (u x))) * r = φ (formal (fun x => G x (u x))) * r := by
  let A : X →L[ℝ] (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have hA (K : X →L[ℝ] ℝ) (hk : ∀ a, A a K = 0) : K = 0 :=
    ContinuousLinearMap.ext fun a => hk a
  have ht (a : X) : φ (formal (A a ∘ L)) * r = φ (formal (A a ∘ G)) * r := by
    simpa only [A,Function.comp_def,ContinuousLinearMap.apply_apply] using h a
  have hA₀ := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X)
    (F := (X →L[ℝ] ℝ) →L[ℝ] ℝ) A (u 0)
  have hU := hA₀.comp hu
  have he := moving_one (C := A) (u := L) (v := G) (L := A ∘ u) (r := r)
    hA hφ hL hG ht hU
  simpa only [A,Function.comp_apply,ContinuousLinearMap.apply_apply] using he

theorem split_centered (hv : AnalyticAt ℝ v 0) (ho : v 0 = o) :
    ∃ D : ι → (ι → ℝ) → X, (∀ i, AnalyticAt ℝ (D i) 0) ∧
      ∀ L : (ι → ℝ) → X →L[ℝ] ℝ, AnalyticAt ℝ L 0 →
        formal (fun x => L x (v x - o)) = ∑ i, formal (fun x : ι → ℝ => x i) *
          formal (fun x => L x (D i x)) := by
  obtain ⟨H,hH,he,_⟩ := Direction.difference hv
  let D (i : ι) := fun x => H x (Pi.single i 1)
  have hD (i) : AnalyticAt ℝ (D i) 0 := analytic_apply hH analyticAt_const
  refine ⟨D,hD,fun L hL => ?_⟩
  have hx : (fun x => L x (v x - o)) =ᶠ[𝓝 0] fun x => ∑ i, x i * L x (D i x) := by
    filter_upwards [he] with x h
    have hu : x - 0 = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [h,ho,add_sub_cancel_left,hu]
    simp only [map_sum,map_smul,smul_eq_mul,D]
  have hπ (i : ι) : AnalyticAt ℝ (fun x : ι → ℝ => x i) 0 :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _
  rw [congr hx,formal_sum (u := fun i x => x i * L x (D i x))
    (fun i => (hπ i).mul (analytic_apply hL (hD i)))]
  exact Finset.sum_congr rfl fun i _ => formal_mul (hπ i) (analytic_apply hL (hD i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ
end
