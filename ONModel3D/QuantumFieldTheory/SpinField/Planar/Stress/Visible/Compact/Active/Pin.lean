module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Definition

/-!
# Exterior differences at fixed positive width

Expand the stress into a pair, leaving the source at zero. Each
exterior index passes the two new magnetic slots and the source
before it is used in the joint convergence theorem.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}

/-- First restrict the joint source profile to a pair and a free exterior word. -/
theorem pair_analytic (hG : Z.Profile ν z G) (l : Fin (m+2) → Fin 2)
    {u v : Point 2} (hd : Function.Injective (withCenter (Fin.cons u (Fin.cons v y)))) :
    AnalyticAt ℝ (fun w => target G c l (Fin.cons u (Fin.cons v w))) y :=
  ((hG.analytic_target l hd).comp (prepend_analytic u (Fin.cons v y))).comp (prepend_analytic v y)

theorem pair_derivatives (hG : Z.Profile ν z G) (l : Fin (m+2) → Fin 2)
    {u v : Point 2} (hd : Function.Injective (withCenter (Fin.cons u (Fin.cons v y))))
    (I : List (Fin m × Fin 3)) :
    derivatives I (fun w => target G c l (Fin.cons u (Fin.cons v w))) y =
      derivatives (liftIndex (liftIndex (liftIndex I))) (jointTarget G c (m+2) l)
        (withCenter (Fin.cons u (Fin.cons v y))) := by
  have ha := hG.analytic_target l hd
  exact (derivatives_cons (F := fun z => target G c l (Fin.cons u z))
    (ha.comp (prepend_analytic u (Fin.cons v y))) I).trans
    ((derivatives_cons ha (liftIndex I)).trans
      (derivatives_cons (hG.analytic l hd) (liftIndex (liftIndex I))))

theorem pair_differences (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Local c n)
    (z : Spacing → Spacing) (l : Fin (m+2) → Fin 2) (j : ℕ) (u v : Site)
    (I : List (Fin m × Fin 3)) (w : Fin m → Site) :
    differences (mesh (n j)) I (fun r => pairing ν (Z.X j)
      (spinWord z (mesh (n j)) l (Fin.cons u (Fin.cons v r)))) w =
      differences (mesh (n j)) (liftIndex (liftIndex (liftIndex I)))
        (Z.source.mixedWord ν z l j) (Fin.cons 0 (Fin.cons u (Fin.cons v w))) := by
  rw [← differences_cons, ← differences_cons, ← differences_cons]
  simp only [PointSource.mixedWord_zero, Local.source]

theorem pair_limit (hG : Z.Profile ν z G)
    {u v : ℕ → Site} {w : ℕ → Fin m → Site} {a b : Point 2}
    (hw : Tendsto (fun j => position (mesh (n j)) ∘ Fin.cons (u j) (Fin.cons (v j) (w j)))
      atTop (𝓝 (Fin.cons a (Fin.cons b y) : Config 2 (m+2))))
    (hd : Function.Injective (withCenter (Fin.cons a (Fin.cons b y))))
    (l : Fin (m+2) → Fin 2) (I : List (Fin m × Fin 3)) :
    Tendsto (fun j => differences (mesh (n j)) I (fun r => pairing ν (Z.X j)
      (spinWord z (mesh (n j)) l (Fin.cons (u j) (Fin.cons (v j) r)))) (w j)) atTop
      (𝓝 (derivatives I (fun r => target G c l (Fin.cons a (Fin.cons b r))) y)) := by
  have ht : Tendsto (fun j => position (mesh (n j)) ∘
      Fin.cons 0 (Fin.cons (u j) (Fin.cons (v j) (w j)))) atTop
      (𝓝 (withCenter (Fin.cons a (Fin.cons b y)))) := by
    have h₀ (t : Spacing) : position t 0 = 0 := by funext i; simp [position]
    refine (Stencil.tendsto_cons (tendsto_const_nhds (x := (0 : Point 2))) hw).congr fun j => ?_
    simp only [Stencil.position_cons, h₀]
  simp only [pair_differences, pair_derivatives hG l hd]
  have he := hG.converges tendsto_id l (liftIndex (liftIndex (liftIndex I)))
    (fun j => Fin.cons 0 (Fin.cons (u j) (Fin.cons (v j) (w j)))) _ hd ht
  rw [one_mul] at he
  exact he

theorem pin_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Local c n)
    (z : Spacing → Spacing) (Δ B : ℝ) (A : Tensor) (l : Fin m → Fin 2) (t : ℝ)
    (j : ℕ) (u : Site) :
    let b := mesh (n j)
    let r := Shell.Visitor.width t b
    pin ν Z z Δ B A l t j u = fun v =>
      ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2 * (spread b r).val) A i *
        pairing ν (Z.X j) (spinWord z b (labels l i) (sites r (u,v) i)) := by
  funext v
  simp only [pin, read_pairing_succ, read_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
