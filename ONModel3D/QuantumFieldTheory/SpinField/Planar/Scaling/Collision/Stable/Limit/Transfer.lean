module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Definition

/-! Relabeling and closure for the half-plane test. For a fixed list of
first-order factors, only a finite set of moments enters the inequality.
Pointwise limits on the allowed words therefore suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

open Filter
open scoped Topology ComplexConjugate

variable {I J : Type} {W : I → Prop} {V : J → Prop}

private theorem good_cons {p : List I} {a : I} (hp : Good W p) (ha : W a) :
    Good W (a :: p) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact ha
  · exact hp i hi

theorem gen_pull (F : Data I) (f : J → I) (l : List (Factor J)) (p n : List J) :
    gen (fun u v => F (u.map f) (v.map f)) l p n =
      gen F (l.map fun a => (a.1, a.2.1, f a.2.2)) (p.map f) (n.map f) := by
  induction l generalizing p n with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨a, _ | _, x⟩ <;> simp only [gen, List.map_cons, ih]

/-- A map of labels can identify sites, including opposite signs. -/
theorem HalfPlane.pull {F : Data I} (h : HalfPlane W F) (f : J → I)
    (hf : ∀ x, V x → W (f x)) : HalfPlane V (fun p n => F (p.map f) (n.map f)) := by
  have hg (p : List J) (hp : Good V p) : Good W (p.map f) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact hf _ (hp _ hj)
  intro l p n hl hp hn x hx
  simp only [gen_pull, List.map_cons]
  refine h _ _ _ ?_ (hg p hp) (hg n hn) _ (hf _ hx)
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact ⟨(hl _ hb).1, hf _ (hl _ hb).2⟩

variable {α : Type*} {L : Filter α} {F : α → Data I} {G : Data I}

theorem tendsto_gen (ht : ∀ p n, Good W p → Good W n →
    Tendsto (fun i => F i p n) L (𝓝 (G p n))) {l : List (Factor I)} (hl : Allowed W l)
    {p n : List I} (hp : Good W p) (hn : Good W n) :
    Tendsto (fun i => gen (F i) l p n) L (𝓝 (gen G l p n)) := by
  induction l generalizing p n with
  | nil => exact ht _ _ hp hn
  | cons a l ih =>
    have ht' : Allowed W l := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have hx := (hl a List.mem_cons_self).2
    rcases a with ⟨a, _ | _, x⟩
    · exact (ih ht' hp hn).add ((ih ht' hp (good_cons hn hx)).const_mul a)
    · exact (ih ht' hp hn).add ((ih ht' (good_cons hp hx) hn).const_mul a)

/-- Both inequalities are closed, including at vanishing denominators. -/
theorem HalfPlane.of_tendsto [L.NeBot] (h : ∀ᶠ i in L, HalfPlane W (F i))
    (ht : ∀ p n, Good W p → Good W n → Tendsto (fun i => F i p n) L (𝓝 (G p n))) :
    HalfPlane W G := by
  intro l p n hl hp hn x hx
  have h0 := (Complex.continuous_conj.tendsto _).comp (tendsto_gen ht hl hp hn)
  have h₁ := (tendsto_gen ht hl (good_cons hp hx) hn).mul h0
  have h₂ := (tendsto_gen ht hl hp (good_cons hn hx)).mul h0
  exact ⟨ge_of_tendsto ((Complex.continuous_re.tendsto _).comp h₁)
      (h.mono fun i hi => (hi l p n hl hp hn x hx).1),
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp h₂)
      (h.mono fun i hi => (hi l p n hl hp hn x hx).2)⟩

theorem HalfPlane.congr {A : Data I} (h : HalfPlane W A)
    (he : ∀ p n, Good W p → Good W n → A p n = G p n) : HalfPlane W G :=
  HalfPlane.of_tendsto (L := atTop (α := ℕ)) (F := fun _ => A) (Eventually.of_forall fun _ => h)
    fun p n hp hn => tendsto_const_nhds.congr fun _ => (he p n hp hn).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
end
