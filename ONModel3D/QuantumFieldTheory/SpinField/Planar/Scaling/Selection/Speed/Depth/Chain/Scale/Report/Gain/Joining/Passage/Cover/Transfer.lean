module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Decouple

/-! Conditional variation with an arbitrary short record. The
exterior distribution on the full wall need only depend on what
the short record determines. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Finset Trace
open scoped Classical

variable {X W C E Y Z A : Type} [Fintype X] [Nonempty X] [Fintype C] [Fintype E]
    [Fintype A] {p : X → ℝ}

omit [Fintype E] in
private theorem extend (hp : ∀ x ∈ univ, 0 < p x) (f : X → Y) (a : X → A) (g : Y → Z)
    (e : X → E) (hf : ∀ x y, g (f x) = g (f y) → e x = e y → f x = f y) :
    ∃ v : Z → A → E → ℝ, (∀ z b j, |v z b j| ≤ 2) ∧
      (∀ x j, (∑ b, conditional univ p (g ∘ f) a (g (f x)) b * v (g (f x)) b j) = 0) ∧
      cost univ p f a g = ∑ x, p x * v (g (f x)) (a x) (e x) := by
  obtain ⟨ψ,hψ,hz,he⟩ := witness hp f a g
  let d := joint (g ∘ f) e
  obtain ⟨r,hr⟩ := factor d f (fun x y h => hf x y (congrArg Prod.fst h) (congrArg Prod.snd h))
  refine ⟨fun z b j => if (z,j) ∈ Set.range d then ψ (f (r (z,j))) b else 0,?_,?_,?_⟩
  · intro z b j
    dsimp only
    split
    · exact hψ _ _
    norm_num
  · intro x j
    by_cases h : (g (f x),j) ∈ Set.range d
    · obtain ⟨y,hy⟩ := h
      simp only [ite_eq_left (show (g (f x),j) ∈ Set.range d from ⟨y,hy⟩)]
      have hd : g (f (r (g (f x),j))) = g (f x) := by
        have h := hr y
        rw [hy] at h
        exact congrArg Prod.fst h.1
      simpa only [hd] using hz (r (g (f x),j))
    simp [h]
  rw [he]
  refine sum_congr rfl fun x _ => ?_
  change _ = p x * if d x ∈ Set.range d then ψ (f (r (d x))) (a x) else 0
  rw [ite_eq_left (show d x ∈ Set.range d from ⟨x,rfl⟩),(hr x).2]

theorem transfer (hp : ∀ x ∈ univ, 0 < p x) (w : X → W) (c : X → C) (e : X → E)
    (f : X → Y) (a : X → A) (g : Y → Z)
    (ha : ∀ x y, c x = c y → a x = a y)
    (he : ∀ x y, g (f x) = g (f y) →
      conditional univ p w e (w x) = conditional univ p w e (w y))
    (hg : ∀ x y, c x = c y → w x = w y → g (f x) = g (f y))
    (hf : ∀ x y, g (f x) = g (f y) → e x = e y → f x = f y) :
    cost univ p f a g ≤ 2 * cost univ p (joint w e) c Prod.fst := by
  obtain ⟨v,hv,hz,heq⟩ := extend hp f a g e hf
  have h := centered hp (g ∘ f) a w e he v hz
  obtain ⟨r,hr⟩ := factor (joint w c) (joint (g ∘ f) a)
    (fun x y h => Prod.ext (hg x y (congrArg Prod.snd h) (congrArg Prod.fst h))
      (ha x y (congrArg Prod.snd h)))
  let u (y : W) (b : C) := v (g (f (r (y,b)))) (a (r (y,b)))
  have hu (x : X) : u (w x) (c x) = v (g (f x)) (a x) :=
    congrArg (fun z => v z.1 z.2) (hr x).2
  rw [heq]
  simp_rw [← hu]
  refine decouple hp w c e u (fun _ _ _ => hv _ _ _) ?_
  simp_rw [hu]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
