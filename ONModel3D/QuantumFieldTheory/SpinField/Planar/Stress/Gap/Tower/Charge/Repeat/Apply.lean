module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Adjoins

/-! # The inner charge in the presence of an outer stress -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Repeat

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ : Fin 3 × Fin 3 → ι} {m : ℕ} {l : Fin m → ι} {y : Config 2 m}
    {V W : Point 2 → Point 2} {f g k : Point 2 → ℝ} {x u : Point 2}

open Grading (Action)
open Tier.Ward (Velocity)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {ρ : E → ι} {A : Action E}

private theorem swap_next {α : Type} (c a b : α) (l : Fin m → α) :
    Fin.cons c (Fin.cons a (Fin.cons b l)) ∘
        Equiv.swap (0 : Fin (m+2)).succ (1 : Fin (m+2)).succ =
      Fin.cons c (Fin.cons b (Fin.cons a l)) := by
  have h := Matrix.cons_swap c (Matrix.vecCons a (Matrix.vecCons b l)) (0 : Fin (m+2)) 1
  rw [Matrix.cons_cons_comp_swap_zero_one] at h
  exact h.symm

theorem charge_swap (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (a b : ι) (l : Fin m → ι) (hi : Function.Injective (Fin.cons x (Fin.cons u y)))
    (hf : Flat (Fin.cons x (Fin.cons u y)) f) :
    charge H τ (Fin.cons a (Fin.cons b l)) (Fin.cons x (Fin.cons u y)) V f =
      charge H τ (Fin.cons b (Fin.cons a l)) (Fin.cons u (Fin.cons x y)) V f := by
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ Set.range (Fin.cons x (Fin.cons u y) : Config 2 (m+2))
  · obtain ⟨i,rfl⟩ := hp
    obtain ⟨_,h⟩ := hf i
    dsimp only
    rw [weight_zero V h,T_zero,T_zero]
  have hh := Fin.cons_injective_iff.mpr ⟨hp,hi⟩
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he := hj.permute hn (Fin.cons (τ (i,j)) (Fin.cons a (Fin.cons b l))) hh
    (Equiv.swap (0 : Fin (m+2)).succ (1 : Fin (m+2)).succ)
  rw [swap_next,swap_next] at he
  exact congrArg (_ * ·) he.symm

theorem in_presence (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (ha : Adjoins H τ ρ A) (w : Velocity) (p : E) (a : ι) (l : Fin m → ι)
    (hy : Function.Injective (withCenter y)) (hf : Isolates (withCenter y) 0 f)
    (hg : Isolates (withCenter y) 0 g) (h : Surrounds f g)
    (hu : u ∈ tsupport (fderiv ℝ f)) :
    charge H τ (Fin.cons a (Fin.cons (ρ p) l)) (Fin.cons u (withCenter y)) w.field g =
      H (m+2) (Fin.cons a (Fin.cons (ρ (w.act A p)) l)) (Fin.cons u (withCenter y)) := by
  have hi := prepend hy hf.flat hu
  have hi' : Function.Injective (withCenter (Fin.cons u y)) := by
    have he := hi.comp (Equiv.swap 0 1).injective
    unfold withCenter at he
    rw [swap_cons] at he
    exact he
  have hg₀ : g =ᶠ[𝓝 0] fun _ => 1 := by simpa only [withCenter,Fin.cons_zero] using hg.here
  have hg₁ (i : Fin (m+1)) : g =ᶠ[𝓝 ((Fin.cons u y : Config 2 (m+1)) i)] fun _ => 0 := by
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact h.outside u hu
    | succ i =>
      rw [Fin.cons_succ]
      simpa only [withCenter,Fin.cons_succ] using hg.there i.succ (Fin.succ_ne_zero i)
  exact (charge_swap hj hn a (ρ p) l hi (h.left.flat hg.flat hu)).trans
    ((ha w p (Fin.cons a l) hi' g hg.smooth hg.compact hg₀ hg₁).trans
      (swap hj hn a (ρ (w.act A p)) l hi).symm)

/-- The inner action is adjoined in the presence of the outer stress. -/
theorem repeated (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (ha : Adjoins H τ ρ A) (v w : Velocity) (p : E) (l : Fin m → ι)
    (hy : Function.Injective (withCenter y)) (hf : Isolates (withCenter y) 0 f)
    (hg : Isolates (withCenter y) 0 g) (h : Surrounds f g) :
    charge H τ (Fin.cons (ρ (w.act A p)) l) (withCenter y) v.field f =
      ∫ u, line H τ (Fin.cons (ρ p) l) (withCenter y) v.field f w.field g u := by
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases hu : u ∈ tsupport (fderiv ℝ f)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (_ * ·) (in_presence hj hn ha w p (τ (i,j)) l hy hf hg h hu).symm
  simp [line,vanishes v.field hu,T_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Repeat
end
