module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Linear

/-! A singleton scalar cluster cannot occur by itself. Its
admission would require a retained neighbor in the same component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion


open Finset Reference Translation.Vacuum
open scoped Classical Topology

variable {I E W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {P : I → Type} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℂ (P i)]
    {p : ∀ i, E → P i} {t : Finset I}

def Direct (u : Finset (Atom I)) := ∃ i, u = {.inl i}

theorem singleton {G : Gas I} {S : Finset I} {i : Atom I}
    (h : admitted G S {i}) : Direct {i} := by
  rcases i with i|t
  · exact ⟨i,rfl⟩
  obtain ⟨_,_,_,_,j,hj,_⟩ := G.mem_marked.mp (h.2
    (mem_toRight.mpr (mem_singleton_self _)))
  cases mem_singleton.mp (mem_toLeft.mp hj)

variable {G : Gas I} {S : Finset I} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem no_linear {u : Finset (Atom I)} {v : Atom I → E → V}
    (hp : ∀ i ∈ u, AnalyticAt ℂ (v i) 0) (h₀ : ∀ i ∈ u, v i 0 = 0)
    (f : ContinuousMultilinearMap ℂ (fun _ : u => V) W)
    (hu : admitted G S u) (hd : ¬ Direct u) :
    HasFDerivAt (𝕜 := ℂ) (fun x => f (fun j => v j.val x)) 0 (0 : E) := by
  refine nonsingle f hp h₀ (hit := fun _ => True) (fun _ _ h => (h trivial).elim) ?_
  rintro ⟨i,rfl,_⟩
  exact hd (singleton hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
