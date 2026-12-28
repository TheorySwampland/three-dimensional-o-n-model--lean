module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Canonical.Derivative
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The scalar observations of the physical feedback matrix, in the
detector basis. Only the original coordinate, insertion and feedback
maps on the strip enter this definition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Canonical

open Terminal Strip Chart Set Module

variable {ι : Type} [Fintype ι] {T : ℝ → Type}
    [∀ a, NormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : ∀ a, T a) (J : G ≃L[ℝ] E) (P : ∀ a, T a → G →L[ℝ] E)
    (Y : ∀ b a, T a → G →L[ℝ] T b) (N : T 1 → G →L[ℝ] G) (b : Basis ι ℝ E)

def entry (i j : ι) (z : T 1) : ℂ := b.equivFunL ((feedback J P N z) (b j)) i

def observation : Observation ι (ι × List ι) :=
  register fun i j => derivatives o J P Y b (entry J P N b i j)

theorem word (i j : ι) (w : List ι) :
    let O := observation o J P Y N b
    O.seed (w.foldl O.shift (O.shift (O.row i) j)) =
      measured o J P Y b (entry J P N b i j) w.length w.get := by
  exact read (fun i j => derivatives o J P Y b (entry J P N b i j)) i j w

theorem first (i j : ι) :
    let O := observation o J P Y N b
    O.seed (O.shift (O.row i) j) = entry J P N b i j (o 1) :=
  initial o J P Y b (entry J P N b i j)

theorem first_zero (hz : N (o 1) = 0) (i j : ι) :
    let O := observation o J P Y N b
    O.seed (O.shift (O.row i) j) = 0 := by
  refine (first o J P Y N b i j).trans ?_
  simp [entry,feedback,hz]

variable [CompleteSpace G] {ρ K : ℝ} {R : ∀ a b, T a →L[ℝ] T b}

theorem analytic (hp : AnalyticAt ℝ (P 1) (o 1)) (he : P 1 (o 1) = J.toContinuousLinearMap)
    (hn : AnalyticAt ℝ N (o 1)) (i j : ι) :
    AnalyticAt ℝ (entry J P N b i j) (o 1) := by
  have h : AnalyticAt ℝ (feedback J P N) (o 1) :=
    analytic_comp (analytic_comp hp hn) ((back_analytic J).comp_of_eq hp he)
  let U : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  exact (Complex.ofRealCLM.analyticAt _).comp ((U.analyticAt _).comp
    (((ContinuousLinearMap.apply ℝ E (b j)).analyticAt _).comp h))

variable [∀ a, CompleteSpace (T a)]

theorem bound (hρ : 0 < ρ)
    (hp : ∀ a ∈ Ioc (0:ℝ) 1, Majorant (P a) (o a) ρ K ∧ P a (o a) = J.toContinuousLinearMap)
    (hy : ∀ r ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ioo 0 r,
      Majorant (Y r a) (o a) ρ (K/(r-a)) ∧ ‖Y r a (o a)‖ ≤ K/(r-a))
    (hn : Majorant N (o 1) ρ K) (hr : Restricts o R P Y) :
    Scale.OneLoss (observation o J P Y N b) := by
  obtain ⟨⟨p,hp',_⟩,he⟩ := hp 1 ⟨one_pos,le_rfl⟩
  obtain ⟨q,hn',_⟩ := hn
  exact one_loss fun i j => estimate o J P Y b hρ hp hy hr
    (analytic o J P N b ⟨p,_,hp'⟩ he ⟨q,_,hn'⟩ i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Canonical
end
