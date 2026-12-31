module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Pay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Disclosure

/-! A payoff or a retained factor only needs to be constant
on the relevant fibers. Extend by zero on missing observations
before applying the two-copy inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open WordJet (Direction testNorm)
open Finset PowerSeries
open scoped Classical
variable {X Y T : Type} {f : X → T} {d : X → Y}

def Reads (d : X → Y) (f : X → T) := ∀ x y, d x = d y → f x = f y

theorem Reads.extend [Zero T] (h : Reads d f) {P : T → Prop} (h₀ : P 0)
    (hp : ∀ x, P (f x)) : ∃ g : Y → T, f = g ∘ d ∧ ∀ y, P (g y) := by
  let g := fun y => if he : ∃ x, d x = y then f he.choose else 0
  refine ⟨g,funext fun x => ?_,fun y => ?_⟩
  · have he : ∃ z, d z = d x := ⟨x,rfl⟩
    simp only [Function.comp_apply,g,dite_eq_left he]
    exact h _ _ he.choose_spec.symm
  unfold g
  split
  · exact hp _
  exact h₀

theorem Reads.function [Zero T] (h : Reads d f) : ∃ g : Y → T, f = g ∘ d := by
  obtain ⟨g,hg,_⟩ := h.extend (P := fun _ => True) trivial (fun _ => trivial)
  exact ⟨g,hg⟩

variable {Ω U V B Z : Type} [Fintype Ω] [Fintype U] [Fintype V] [Fintype B] [Fintype Z]

open WordJet.Shield (mix Cut)

def near (x : Bundle B U V Z) := x.1.2.1
def far (x : Bundle B U V Z) := (x.1.1,x.1.2.2,x.2)

def Factors (u : Ω → U) (v : Ω → V) (F : Ω → Direction) :=
  ∃ A D : Ω → Direction, (∀ x, F x = A x * D x) ∧ Reads u A ∧ Reads v D

variable {m H : Ω → ℝ} {F : Ω → Direction} {π : Ω → Bundle B U V Z}
    {q : Ω → ℝ} {r : Bundle B U V Z → ℝ}
    {T₀ δ K : ℝ} {k : ℕ}

theorem compress {C₀ : Type} [Fintype C₀] {b : Ω → C₀}
    (hP : Push q r π) (e : C₀ ≃ B × Z) (he : ∀ x, label (π x) = e (b x))
    (hr : ∀ y, 0 ≤ r y) (hs : mix univ r label exchange δ)
    (hm : ∀ x, |m x| ≤ 1) (hH : ∀ x, |H x| ≤ 1)
    (hi : Reads (near ∘ π) m) (ho : Reads (far ∘ π) H)
    (hf : Factors (near ∘ π) (far ∘ π) F)
    (ht : 0 < T₀) (hw : ∑ x, q x * testNorm k 1 (F x)^4 ≤ K) :
    |coeff k (determinant q b F m H)| ≤ T₀*δ + 2*(2*K)/T₀ := by
  obtain ⟨M,rfl,hM⟩ := hi.extend (P := fun x => |x| ≤ 1) (by simp) hm
  obtain ⟨G,rfl,hG⟩ := ho.extend (P := fun x => |x| ≤ 1) (by simp) hH
  obtain ⟨A,D,hF,hA,hD⟩ := hf
  obtain ⟨I,rfl⟩ := hA.function
  obtain ⟨J,rfl⟩ := hD.function
  let R := fun x : Bundle B U V Z => I (near x) * J (far x)
  have h₀ : F = R ∘ π := funext hF
  have hc : Cut univ label (M ∘ near) (G ∘ far) exchange R := by
    refine ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,?_⟩
    intro x _ y _ _
    change I (near y) * J (far x) * (I (near x) * J (far y)) = _
    unfold R
    ring
  have hk : ∑ x, r x * testNorm k 1 (R x)^4 ≤ K := by
    rw [← hP (fun x => testNorm k 1 (R x)^4)]
    rw [h₀] at hw
    exact hw
  rw [h₀]
  change |coeff k (determinant q b (R ∘ π) ((M ∘ near) ∘ π) ((G ∘ far) ∘ π))| ≤ _
  rw [hP.determinant_eq e he]
  exact pay hr (fun _ => hM _) (fun _ => hG _) hc hs ht hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
