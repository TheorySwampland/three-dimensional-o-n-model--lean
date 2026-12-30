module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Build

/-! A top record is one exact transition from a constant prior. Its only possible large increment is counted separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet Meet.Sparse
open scoped Classical

variable {D P : Pair} {s : Scheme} {N k : ℕ} {c : ℝ}

abbrev Readable (P D : Pair) := Observation P D (fun _ => 0) (fun _ => 0)

abbrev Built (s : Scheme) (D : Pair) (N k : ℕ) (c : ℝ) :=
  Builds s D id N k c (fun _ => 0)

theorem Realizes.readable {u : P.Ω → D.Ω} (h : Realizes P D u id) : Readable P D := by
  have hm (x) (hx : x ∈ P.atoms) : u x ∈ D.atoms := by
    simpa using h.maps x hx
  refine ⟨fun x y => if u x = y then 1 else 0,fun x _ y _ => ?_,fun x hx => ?_,fun y hy => ?_⟩
  · dsimp only
    split <;> norm_num
  · simp [hm x hx]
  let g := fun z : D.Ω => if z = y then (1:ℝ) else 0
  refine ⟨?_,?_,by simp⟩
  · exact ((h.left g).trans (by simp [g,hy])).symm
  exact ((h.right g).trans (by simp [g,hy])).symm

theorem Built.pull {f : P.Ω → D.Ω} (h : Built s P N k c) (hf : Realizes P D f id) :
    Built s D N k c :=
  h.transfer f hf (fun _ _ => le_rfl)

private def own (D : Pair) : Marginal D where
  data := D
  read := id
  maps _ h := h
  law y hy := by simp [sum_filter,hy]

private def initial (D : Pair) : Transition D :=
  ⟨own D,(Realizes.refl D (fun _ => ())).marginal⟩

private def single (D : Pair) : History where
  law := D
  length := 1
  step _ := initial D
  left _ := D.p
  right _ := D.q
  l_nonneg _ _ := D.left
  r_nonneg _ _ := D.right
  l_path := by funext x; simp [path]
  r_path := by funext x; simp [path]

private theorem exact_switch {X : Type} (S : Finset X) {U V : ℕ → X → ℝ} {ε : ℝ}
    (he : 0 ≤ ε) (h : ∀ x ∈ S, U 0 x = V 0 x) : Switch S U V 1 0 ε := by
  refine ⟨X,inferInstance,S,id,fun _ => 0,fun _ hx => hx,fun x hx => ?_,fun y hy => ?_,?_⟩
  · simp [h x hx]
  · have hu : S.filter (fun z => id z = y) = {y} := by
      ext z
      simp only [mem_filter,id_eq,mem_singleton]
      exact ⟨And.right,fun he => ⟨he.symm ▸ hy,he⟩⟩
    rw [hu,sum_singleton]
    simp [suffix]
  simpa using he

theorem start (ht : 0 ≤ s.tolerance) (hp : ∑ x ∈ D.atoms, D.p x = 1)
    (hq : ∑ x ∈ D.atoms, D.q x = 1) (ha : s.allowed D (view D (fun _ => ()))) :
    Built s D 1 1 0 := by
  refine ⟨single D,id,Realizes.refl D id,le_rfl,?_,fun _ _ => ha,?_⟩
  · intro i hi
    change i < 1 at hi
    have hi' : i = 0 := by omega
    subst i
    constructor
    · refine exact_switch D.atoms ht fun x _ => ?_
      change D.p x = D.p x / mass D.atoms D.p (fun _ => ()) ()
      simp [mass,hp]
    refine exact_switch D.atoms ht fun x _ => ?_
    change D.q x = D.q x / mass D.atoms D.q (fun _ => ()) ()
    simp [mass,hq]
  have he (x : (single D).law.Ω) : strikes (single D) s.level x ≤ 1 := by
    rw [strikes_eq]
    exact (card_filter_le ..).trans_eq (card_range _)
  simp [risk,fun x => not_lt_of_ge (he x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
