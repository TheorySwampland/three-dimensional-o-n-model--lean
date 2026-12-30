module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Observe

/-! A finite view of a pair of laws. The same projection may be implemented in two different sample spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet Meet.Sparse
open scoped Classical

variable {X Y Z : Type} {P D : Pair}

def mass (S : Finset X) (p : X → ℝ) (f : X → Y) (y : Y) : ℝ :=
  ∑ x ∈ S with f x = y, p x

theorem mass_sum (S : Finset X) (p : X → ℝ) (f : X → Y) (g : Y → ℝ) :
    (∑ y ∈ S.image f, mass S p f y * g y) = ∑ x ∈ S, p x * g (f x) := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image f)
    (g := f) (fun _ hx => mem_image_of_mem _ hx)]
  refine sum_congr rfl fun y _ => ?_
  rw [mass,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem mass_positive {S : Finset X} {p : X → ℝ} {f : X → Y}
    (hp : ∀ x ∈ S, 0 < p x) {y : Y} (hy : y ∈ S.image f) : 0 < mass S p f y := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact sum_pos (fun _ hw => hp _ (mem_filter.mp hw).1) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

/-- All the displayed atoms have positive mass for both alternatives. -/
def Positive (P : Pair) : Prop :=
  (∀ x ∈ P.atoms, 0 < P.p x) ∧ (∀ x ∈ P.atoms, 0 < P.q x)

abbrev view (D : Pair) (f : D.Ω → Y) : Pair where
  Ω := Y
  atoms := D.atoms.image f
  p := mass D.atoms D.p f
  q := mass D.atoms D.q f
  left _ _ := sum_nonneg fun x hx => D.left x (mem_filter.mp hx).1
  right _ _ := sum_nonneg fun x hx => D.right x (mem_filter.mp hx).1

theorem Positive.view (h : Positive D) (f : D.Ω → Y) : Positive (view D f) :=
  ⟨fun _ hy => mass_positive h.1 hy,fun _ hy => mass_positive h.2 hy⟩

/-- The record of the current history and the prescribed view have the same two laws. -/
structure Realizes (P D : Pair) (u : P.Ω → Y) (f : D.Ω → Y) : Prop where
  maps : ∀ x ∈ P.atoms, u x ∈ D.atoms.image f
  left : ∀ g : Y → ℝ, (∑ x ∈ P.atoms, P.p x * g (u x)) = ∑ z ∈ D.atoms, D.p z * g (f z)
  right : ∀ g : Y → ℝ, (∑ x ∈ P.atoms, P.q x * g (u x)) = ∑ z ∈ D.atoms, D.q z * g (f z)

namespace Realizes

variable {u : P.Ω → Y} {f : D.Ω → Y} (h : Realizes P D u f)

theorem refl (P : Pair) (u : P.Ω → Y) : Realizes P P u u :=
  ⟨fun _ hx => mem_image_of_mem _ hx,fun _ => rfl,fun _ => rfl⟩

include h

theorem map (k : Y → Z) : Realizes P D (k ∘ u) (k ∘ f) := by
  refine ⟨fun x hx => ?_,fun g => h.left (g ∘ k),fun g => h.right (g ∘ k)⟩
  obtain ⟨z,hz,he⟩ := mem_image.mp (h.maps x hx)
  exact mem_image.mpr ⟨z,hz,congrArg k he⟩

theorem trans {B : Pair} {v : B.Ω → Y} (h' : Realizes D B f v) :
    Realizes P B u v := by
  refine ⟨fun x hx => ?_,fun g => (h.left g).trans (h'.left g),
    fun g => (h.right g).trans (h'.right g)⟩
  obtain ⟨z,hz,he⟩ := mem_image.mp (h.maps x hx)
  exact he ▸ h'.maps z hz

theorem masses (y : Y) :
    mass P.atoms P.p u y = mass D.atoms D.p f y ∧
    mass P.atoms P.q u y = mass D.atoms D.q f y := by
  let g := fun z : Y => if z = y then (1:ℝ) else 0
  simpa only [mass,sum_filter,g,mul_ite,mul_one,mul_zero] using And.intro (h.left g) (h.right g)

def marginal : Marginal P where
  data := view D f
  read := u
  maps := h.maps
  law y _ := by
    rw [sum_add_distrib]
    exact congrArg₂ (· + ·) (h.masses y).1 (h.masses y).2

theorem observes : Observation P (view D f) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun x y => if u x = y then 1 else 0,fun x _ y _ => ?_,fun x hx => ?_,fun y _ => ?_⟩
  · dsimp only
    split <;> norm_num
  · change (∑ y ∈ D.atoms.image f, if u x = y then (1:ℝ) else 0) ≤ 1
    simp [h.maps x hx]
  simp only [mul_ite,mul_one,mul_zero]
  simp only [← sum_filter,sum_const_zero]
  exact ⟨(h.masses y).1.symm,(h.masses y).2.symm,True.intro⟩

end Realizes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
