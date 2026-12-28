module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Coordinate.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Divergence.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Filtration

/-!
# Physical translations of the spin-two sector

The geometric derivative differentiates the first center. This reverses
the displacement sign in the plane form. In the energy-three spin-two
sector the residual translation vanishes, so each column of a multiplet
is conserved in every separated correlation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Grading (Action)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {R : Tower.Readings P} {S : Tower.Symmetry P} {A : Action P.carrier}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {ρ : E → ι}
    {m : ℕ} {y : Config 2 m} {p : Point 2}

theorem head_derivative {F : Config 2 (m+1) → ℝ}
    (hf : DifferentiableAt ℝ F (Fin.cons p y)) (i : Fin 3) :
    fderiv ℝ (fun q : Point 2 => F (Fin.cons q y)) p (axis i) =
      fderiv ℝ F (Fin.cons p y) (Difference.tangent (0,i)) := by
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin (m+1) => Point 2) 0
  have hL : HasFDerivAt (fun q : Point 2 => (Fin.cons q y : Config 2 (m+1))) L p := by
    have he : (fun q : Point 2 => (Fin.cons q y : Config 2 (m+1))) =
        fun q => L q + (Fin.cons 0 y : Config 2 (m+1)) := by
      funext q j
      change (Fin.cons q y : Config 2 (m+1)) j = (Pi.single 0 q : Config 2 (m+1)) j +
        (Fin.cons 0 y : Config 2 (m+1)) j
      cases j using Fin.cases <;> simp
    rw [he]
    exact L.hasFDerivAt.add_const _
  have hd : HasFDerivAt (fun q : Point 2 => F (Fin.cons q y))
      ((fderiv ℝ F (Fin.cons p y)).comp L) p := hf.hasFDerivAt.comp p hL
  rw [hd.fderiv]
  rfl

theorem translation_of_filtration (h : Tier.Ward.Filtration R S A) (hs : Tower.ClosedSecant P)
    (hj : PointSource.Joint ν Y H) (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X) :
    Translation H (fun x : P.carrier => ρ x) A (Tier.sector A (P.quotient.space 3) 4 3) := by
  intro x hx i m l y p hw
  let f : Fin (m+1) → ι := Fin.cons (ρ x) l
  have he (a : ι) : Function.update f 0 a = Fin.cons a l := by
    funext j
    cases j using Fin.cases <;> simp [f]
  have hh := h.complete.word_derivative S hs hj hd hρ f 0 hw i x
  rw [he, P.project_val, h.coordinate hx, he] at hh
  rw [head_derivative (hj.analytic _ hw).differentiableAt i]
  exact hh

variable {B : Action E} {L : Submodule ℝ E} {F : Fin 3 → Fin 3 → E}

theorem Multiplet.divergence (hF : Multiplet B L F)
    (hdiv : ∀ k, B.divergence (fun i => F i k) = 0)
    (ht : Translation H ρ B L)
    (l : Fin m → ι) (hy : Function.Injective (Fin.cons p y))
    (hl : IsLinearMap ℝ (fun x => H (m+1) (Fin.cons (ρ x) l) (Fin.cons p y))) (k : Fin 3) :
    ∑ i, fderiv ℝ (fun q : Point 2 =>
        H (m+1) (Fin.cons (ρ (F i k)) l) (Fin.cons q y)) p (axis i) = 0 := by
  let f := hl.mk' _
  calc
    _ = ∑ i, -f (B.P i (F i k)) :=
      Finset.sum_congr rfl fun i _ => ht _ (hF.closed i k) i l hy
    _ = -f (B.divergence (fun i => F i k)) := by
      rw [Action.divergence, map_sum, Finset.sum_neg_distrib]
    _ = 0 := by rw [hdiv, map_zero, neg_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
