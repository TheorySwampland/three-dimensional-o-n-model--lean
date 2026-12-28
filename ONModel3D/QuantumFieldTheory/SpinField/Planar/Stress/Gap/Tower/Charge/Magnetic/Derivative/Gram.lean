module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Derivative.Atom

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror

open Filter
open scoped Topology ContDiff

/-! The kernel used to estimate a derivative only sees two copies of
the marked label. The reflected point stays separated at the basepoint. -/

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius

variable {ι : Type} {ρ ε : ℝ} {N : ℕ} {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
    {α : ι} {p : Point 2} {H : PointSource.Collection ι}
    {n : ℕ → ℕ} {Y : ι → PointSource n} {ν : ProbabilityMeasure (SpinConfiguration 2)}

def reflectionPair (H : PointSource.Collection ι) (σ : Fin 2 → ι)
    (τ : Fin 3 × Fin 3 → ι) (ρ : ℝ) (α : ι) (p q : Point 2) : ℝ :=
  parity σ τ α * H 2 (Fin.cons α (fun _ : Fin 1 => α))
    (Fin.cons p (fun _ : Fin 1 => reflect ρ q))

theorem gram_atom (H : PointSource.Collection ι) (ha : α ∈ Set.range σ ∨ α ∈ Set.range τ)
    (hp : ρ < p 0) {q : Point 2} (hq : ρ < q 0) :
    gram H (atom ha hp) (atom ha hq) = reflectionPair H σ τ ρ α p q := by
  have hs : (atom ha hq).sign = parity σ τ α := by
    change (∏ _ : Fin 1, parity σ τ α) = parity σ τ α
    simp
  rw [gram,B_atom,hs]
  rfl

private theorem reflect_smooth (ρ : ℝ) : ContDiff ℝ ∞ (reflect ρ) := by
  refine contDiff_pi.mpr fun i => ?_
  by_cases h : i = 0
  · subst i
    simp only [reflect_zero]
    fun_prop
  simp only [reflect,Function.update_of_ne h]
  fun_prop

theorem pair_smooth (hj : PointSource.Joint ν Y H) (hp : ρ < p 0)
    (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) (α : ι) (v : Point 2) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ =>
      reflectionPair H σ τ ρ α (p + z.1 • v) (p + z.2 • v)) (0,0) := by
  let F : ℝ × ℝ → Config 2 2 := fun z =>
    Fin.cons (p + z.1 • v) (fun _ : Fin 1 => reflect ρ (p + z.2 • v))
  have hf : ContDiff ℝ ∞ F := by
    refine contDiff_pi.mpr fun i => ?_
    cases i using Fin.cases with
    | zero =>
      simp only [F,Fin.cons_zero]
      fun_prop
    | succ k =>
      simp only [F,Fin.cons_succ]
      exact (reflect_smooth ρ).comp (contDiff_const.add (contDiff_snd.smul contDiff_const))
  have hi : Function.Injective (F (0,0)) := by
    simp only [F,zero_smul,add_zero]
    refine Fin.cons_injective_iff.mpr ⟨?_,Function.injective_of_subsingleton _⟩
    rintro ⟨i,he⟩
    have h := congrFun he 0
    change reflect ρ p 0 = p 0 at h
    rw [reflect_zero] at h
    linarith
  exact contDiffAt_const.mul ((hj.analytic (Fin.cons α (fun _ : Fin 1 => α)) hi).contDiffAt.comp
    (0,0) hf.contDiffAt)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror
end
