module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Definition

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror

open Filter
open scoped Topology ContDiff

/-! One marked point above the reflecting plane. Casting the length
of the concatenated word to a successor does not permute its slots. -/

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius

variable {ι : Type} {ρ ε : ℝ} {N : ℕ} {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
    {α : ι} {p : Point 2} {H : PointSource.Collection ι}
    {n : ℕ → ℕ} {Y : ι → PointSource n} {ν : ProbabilityMeasure (SpinConfiguration 2)}

def atom (ha : α ∈ Set.range σ ∨ α ∈ Set.range τ) (hp : ρ < p 0) : Positive σ τ ρ :=
  ⟨1,fun _ => α,fun _ => p,Function.injective_of_subsingleton _,fun _ => hp,fun _ => ha⟩

private theorem cast_reading (H : PointSource.Collection ι) {k m : ℕ}
    (e : k = m) (l : Fin m → ι) (x : Config 2 m) :
    H k (l ∘ Fin.cast e) (x ∘ Fin.cast e) = H m l x := by
  subst k
  rfl

theorem B_atom (H : PointSource.Collection ι)
    (ha : α ∈ Set.range σ ∨ α ∈ Set.range τ) (hp : ρ < p 0) (w : Word ι ρ) :
    B H (atom ha hp) w = H (w.length+1) (Fin.cons α w.label) (Fin.cons p w.point) := by
  simp only [B,atom,Fin.append_left_eq_cons]
  exact cast_reading H _ _ _

theorem cons_distinct (hp : ρ < p 0) (w : Word ι ρ) :
    Function.Injective (Fin.cons p w.point) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,w.distinct⟩
  rintro ⟨j,rfl⟩
  exact (w.below j).not_ge hp.le

theorem atom_differentiable (hj : PointSource.Joint ν Y H) (hp : ρ < p 0)
    (α : ι) (w : Word ι ρ) :
    DifferentiableAt ℝ (fun x => H (w.length+1) (Fin.cons α w.label)
      (Fin.cons x w.point)) p := by
  have h : ContDiff ℝ ∞ (fun x : Point 2 => (Fin.cons x w.point : Config 2 (w.length+1))) := by
    refine contDiff_pi.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact contDiff_id
    | succ k => simp only [Fin.cons_succ]; exact contDiff_const
  exact (hj.analytic (Fin.cons α w.label) (cons_distinct hp w)).differentiableAt.comp p
    (h.differentiable (by simp) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror
end
