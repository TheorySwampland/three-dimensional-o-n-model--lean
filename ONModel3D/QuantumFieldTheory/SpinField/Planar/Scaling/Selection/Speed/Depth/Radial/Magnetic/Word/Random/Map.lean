module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Push

/-! A bijective recoding of the base does not change a conditional-pair comparison. Any readout on the original carrier can be completed away from the image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random

open Finset WordJet
open Magnetic.Word.Cross (Push Reads)
open scoped Classical

variable {Ω Ξ B I J : Type} [Fintype Ω] [Fintype Ξ] [Fintype I] [Fintype J]
    {q : Ω → ℝ} {r : Ξ → ℝ} {b : Ω → B} {σ : Ω → Ω → Ω} {δ : ℝ}

open WordJet.Shield (mix total)

theorem recode {D : Type} (e : B ≃ D) (h : mix univ q b σ δ) :
    mix univ q (e ∘ b) σ δ := by
  intro T hT G hG
  specialize h T hT G hG
  simpa only [total,Shield.twin,Shield.kernel,Shield.mass,Function.comp_apply,
    Equiv.apply_eq_iff_eq] using h

def representative [Nonempty Ω] (d : Ω → Ξ) (y : Ξ) :=
  if he : ∃ x, d x = y then he.choose else Classical.arbitrary Ω

omit [Fintype Ξ] in
theorem representative_read [Nonempty Ω] (d : Ω → Ξ) (x : Ω) :
    d (representative d (d x)) = d x := by
  have he : ∃ y, d y = d x := ⟨x,rfl⟩
  rw [representative,dite_eq_left he]
  exact he.choose_spec

omit [Fintype Ξ] in
theorem select [Nonempty Ω] {T : Type} {d : Ω → Ξ} {g : Ω → T} (h : Reads d g) (x : Ω) :
    g x = g (representative d (d x)) :=
  h _ _ (representative_read d x).symm

theorem swap_mix [Fintype B] {u : Ω → I} {v : Ω → J} {w : B × I × J → ℝ}
    (h : Push q w (fun x => (b x,u x,v x))) (hm : mix univ q b σ δ)
    (hb : ∀ x y, b x = b y → b (σ x y) = b x)
    (hu : ∀ x y, b x = b y → u (σ x y) = u y)
    (hv : ∀ x y, b x = b y → v (σ x y) = v x) :
    mix univ w Prod.fst Ring.swap δ := by
  refine push_mix (σ := σ) h ?_ hm
  intro x y he
  exact Prod.ext (hb x y he) (Prod.ext (hu x y he) (hv x y he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
