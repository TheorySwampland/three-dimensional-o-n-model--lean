module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Record

/-! The full-prefix determinant can be evaluated on any common carrier supporting its retained factors, even when the discarded strip changes with the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Finset PowerSeries WordJet
open WordJet.Shield (mix defect estimate)
open WordJet.Refine (project mean)
open Magnetic.Word.Cross (Push)
open scoped Classical

variable {Ω Ξ B U V : Type} [Fintype Ω] [Fintype Ξ]
    {q : Ω → ℝ} {r : Ξ → ℝ} {f : Ω → Ξ} {b : Ω → B} {u : Ω → U} {v : Ω → V}
    {F : Ω → Direction} {k : ℕ} {K T δ : ℝ}

theorem project_push (h : Push q r f) (a : Ξ → B) (G : Ξ → Direction) (x : Ω) :
    project univ q (a ∘ f) (G ∘ f) x = project univ r a G (f x) := by
  have hm := h (fun y => if a y = a (f x) then 1 else 0)
  have hw := h.series (fun y => if a y = a (f x) then G y else 0)
  simp only [mul_ite,mul_one,mul_zero] at hm hw
  simp only [project,mean,sum_filter,Function.comp_apply,hm,hw]

theorem defect_push (h : Push q r f) (a : Ξ → B) (c : Ξ → U) (d : Ξ → V)
    (G : Ξ → Direction) (x : Ω) :
    defect (a ∘ f) (c ∘ f) (d ∘ f) univ q (G ∘ f) x =
      defect a c d univ r G (f x) := by
  unfold defect
  exact congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (project_push h (fun x => (a x,c x,d x)) G x) (project_push h a G x))
    (congrArg₂ (· * ·) (project_push h (fun x => (a x,d x)) G x)
      (project_push h (fun x => (a x,c x)) G x))

def Reduced (q : Ω → ℝ) (b : Ω → B) (u : Ω → U) (v : Ω → V)
    (F : Ω → Direction) (δ : ℝ) : Prop :=
  ∃ (Ξ : Type) (_ : Fintype Ξ) (f : Ω → Ξ) (r : Ξ → ℝ) (a : Ξ → B)
    (c : Ξ → U) (d : Ξ → V) (G : Ξ → Direction) (σ : Ξ → Ξ → Ξ),
    Push q r f ∧ b = a ∘ f ∧ u = c ∘ f ∧ v = d ∘ f ∧ F = G ∘ f ∧
    (∀ x, 0 ≤ r x) ∧ WordJet.Shield.Cut univ a c d σ G ∧ mix univ r a σ δ

theorem Reduced.bound (h : Reduced q b u v F δ) (ht : 0 < T)
    (hm : ∑ x, q x * testNorm k 1 (F x)^4 ≤ K) :
    ∑ x, q x * |coeff k (defect b u v univ q F x)| ≤ T*δ + 8*K/T := by
  obtain ⟨Ξ,_,f,r,a,c,d,G,σ,hp,rfl,rfl,rfl,rfl,hr,hs,hmix⟩ := h
  have hi := hp (fun y => testNorm k 1 (G y)^4)
  have he := hp (fun y => |coeff k (defect a c d univ r G y)|)
  simp_rw [defect_push hp]
  exact he.trans_le (estimate (fun y _ => hr y) ht hs hmix (hi.symm.trans_le hm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
