module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Derivative.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Derivative.Slope

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror

open Filter
open scoped Topology ContDiff

/-! The first derivative of the spectator error is uniformly small.
The constant only uses the two-point kernel of the positive label
and the chosen basepoint, direction and reflecting plane. -/

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius

variable {ι : Type} {ρ ε : ℝ} {N : ℕ} {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
    {α : ι} {p : Point 2} {H : PointSource.Collection ι}
    {n : ℕ → ℕ} {Y : ι → PointSource n} {ν : ProbabilityMeasure (SpinConfiguration 2)}

private def readAt (H : PointSource.Collection ι) (α : ι) (w : Word ι ρ)
    (x : Point 2) := H (w.length+1) (Fin.cons α w.label) (Fin.cons x w.point)

private theorem ray_read (hj : PointSource.Joint ν Y H) (hp : ρ < p 0)
    (α : ι) (v : Point 2) (w : Word ι ρ) :
    HasDerivAt (fun s : ℝ => readAt H α w (p + s • v))
      (fderiv ℝ (readAt H α w) p v) 0 := by
  have he : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have hf : HasFDerivAt (readAt H α w) (fderiv ℝ (readAt H α w) p) (p + (0:ℝ) • v) := by
    rw [zero_smul,add_zero]
    exact (atom_differentiable hj hp α w).hasFDerivAt
  exact hf.comp_hasDerivAt 0 he

theorem derivative_bound (hj : PointSource.Joint ν Y H)
    (ha : α ∈ Set.range σ ∨ α ∈ Set.range τ) (hp : ρ < p 0) (v : Point 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : Word ι ρ} {N : ℕ} {ε : ℝ} {c : Fin N → ℝ}
      {u : Fin N → Word (Fin 2) ρ}, 0 ≤ ε → Approx H w ε c u σ τ →
      |fderiv ℝ (fun x => H (w.length+1) (Fin.cons α w.label) (Fin.cons x w.point)) p v -
        ∑ i, c i * fderiv ℝ (fun x => H ((u i).length+1) (Fin.cons α (σ ∘ (u i).label))
          (Fin.cons x (u i).point)) p v| ≤ ε * C := by
  let k := fun z : ℝ × ℝ => reflectionPair H σ τ ρ α (p+z.1 • v) (p+z.2 • v)
  refine ⟨Real.sqrt |mixed k (0,0)| + 1,add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos,?_⟩
  intro w m e c u he h
  let f := fun t : ℝ => readAt H α w (p + t • v) -
    ∑ i, c i * readAt H α ((u i).map σ) (p + t • v)
  have hf : HasDerivAt f (fderiv ℝ (readAt H α w) p v -
      ∑ i, c i * fderiv ℝ (readAt H α ((u i).map σ)) p v) 0 :=
    (ray_read hj hp α v w).sub (HasDerivAt.fun_sum
      (fun i _ => (ray_read hj hp α v ((u i).map σ)).const_mul (c i)))
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), ρ < (p+t • v) 0 := by
    have hu : Continuous (fun t : ℝ => (p+t • v) 0) := by fun_prop
    have hv : ρ < (p+(0:ℝ) • v) 0 := by simpa using hp
    exact eventually_nhdsWithin_of_eventually_nhds ((hu.tendsto _).eventually_const_lt hv)
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), (f t - f 0)^2 ≤ e^2 * increment k t := by
    filter_upwards [hm] with t ht
    have hs := h.sub (atom ha ht) (atom ha hp)
    simp only [error,B_atom,gram_atom] at hs
    have hsub (a b c : ℝ) : a - (b - c) = a - b + c := by ring
    rw [increment,hsub _ (k (0,t)) (k (0,0))]
    simpa only [f,k,readAt,zero_smul,add_zero] using hs
  exact (slope_bound (pair_smooth hj hp σ τ α v) hf he hi).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he)

theorem derivative_configuration (hj : PointSource.Joint ν Y H)
    (hp : ρ < p 0) (α : ι) (v : Point 2) (w : Word ι ρ) :
    fderiv ℝ (fun x => H (w.length+1) (Fin.cons α w.label) (Fin.cons x w.point)) p v =
      fderiv ℝ (H (w.length+1) (Fin.cons α w.label)) (Fin.cons p w.point)
        (Pi.single 0 v) := by
  let q := fun t : ℝ => (Fin.cons (p+t • v) w.point : Config 2 (w.length+1))
  have hq : HasDerivAt q (Pi.single 0 v) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    cases i using Fin.cases with
    | zero =>
      simp only [q,Fin.cons_zero,Pi.single_eq_same]
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
    | succ i =>
      simp only [q,Fin.cons_succ,Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
      exact hasDerivAt_const _ _
  have h := (hj.analytic (Fin.cons α w.label) (cons_distinct hp w)).differentiableAt.hasFDerivAt
  have he : Fin.cons p w.point = q 0 := by simp [q]
  rw [he] at h ⊢
  exact (ray_read hj hp α v w).unique (h.comp_hasDerivAt 0 hq)

theorem configuration_bound (hj : PointSource.Joint ν Y H)
    (ha : α ∈ Set.range σ ∨ α ∈ Set.range τ) (hp : ρ < p 0) (v : Point 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : Word ι ρ} {N : ℕ} {ε : ℝ} {c : Fin N → ℝ}
      {u : Fin N → Word (Fin 2) ρ}, 0 ≤ ε → Approx H w ε c u σ τ →
      |fderiv ℝ (H (w.length+1) (Fin.cons α w.label)) (Fin.cons p w.point) (Pi.single 0 v) -
        ∑ i, c i * fderiv ℝ (H ((u i).length+1) (Fin.cons α (σ ∘ (u i).label)))
          (Fin.cons p (u i).point) (Pi.single 0 v)| ≤ ε * C := by
  obtain ⟨C,hC,h⟩ := derivative_bound hj ha hp v
  refine ⟨C,hC,?_⟩
  intro w m e c u he hu
  have hv (i : Fin m) := derivative_configuration hj hp α v ((u i).map σ)
  simp only [Word.map] at hv
  have hz := h he hu
  simp only [derivative_configuration hj hp α v w,hv] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror
end
