module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Term

/-! An individual critical component commutes with linear readings, finite combinations of templates and interlacing of the common scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Module
open scoped Classical

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : ℕ}

structure Component (p : ℕ) (x c : ℕ → E) : Prop where
  finite : Polynomial p c
  rest : ∀ μ : Dual ℝ E, Modes p {1}ᶜ (fun n => μ (x n - c n))

variable {x y c d : ℕ → E}

theorem Polynomial.map (h : Polynomial p x) (L : E →ₗ[ℝ] F) :
    Polynomial p (fun n => L (x n)) := by
  obtain ⟨k,hk⟩ := h
  have hx : Term p k 1 x := by
    have he : (shift p 1 : (ℕ → E) → ℕ → E) = delta p := by
      funext z n
      rw [shift,one_smul]
      rfl
    rwa [Term,he]
  exact (hx.map L).polynomial

theorem Component.map (h : Component p x c) (L : E →ₗ[ℝ] F) :
    Component p (fun n => L (x n)) (fun n => L (c n)) := by
  refine ⟨h.finite.map L,fun μ => ?_⟩
  simp only [← map_sub]
  exact h.rest (μ.comp L)

theorem Component.sub (h : Component p x c) (g : Component p y d) :
    Component p (x-y) (c-d) := by
  refine ⟨h.finite.sub g.finite,fun μ => ?_⟩
  simpa only [Pi.sub_apply,← map_sub,sub_sub_sub_comm (x _) (y _)] using
    (h.rest μ).sub (g.rest μ)

theorem Component.add (h : Component p x c) (g : Component p y d) :
    Component p (fun n => x n + y n) (fun n => c n + d n) := by
  have hh := h.sub (g.map (-LinearMap.id))
  simpa only [Pi.sub_def,LinearMap.neg_apply,LinearMap.id_apply,sub_neg_eq_add] using hh

theorem Component.zero (p : ℕ) : Component p (fun _ => (0:E)) (fun _ => 0) :=
  ⟨⟨0,rfl⟩,fun μ => .small (by simp)⟩

theorem component_sum {ι : Type} {s : Finset ι} {x c : ι → ℕ → E}
    (h : ∀ i ∈ s, Component p (x i) (c i)) :
    Component p (fun n => ∑ i ∈ s, x i n) (fun n => ∑ i ∈ s, c i n) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Component.zero p
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem interlace (hp : 0 < p)
    (h : ∀ r < p, Component 1 (stride p r x) (stride p r c)) : Component p x c := by
  refine ⟨polynomial_stride hp (fun i hi => (h i hi).finite),fun μ => modes_stride hp ?_⟩
  exact fun i hi => (h i hi).rest μ

theorem Component.congr (h : Component p x c) (he : x =ᶠ[atTop] y) : Component p y c := by
  refine ⟨h.finite,fun μ => ?_⟩
  have ht : Tendsto (fun n => μ (y n - c n) - μ (x n - c n)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with n hn
    rw [hn,sub_self]
  simpa only [sub_add_cancel] using (Modes.small ht).add (h.rest μ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
