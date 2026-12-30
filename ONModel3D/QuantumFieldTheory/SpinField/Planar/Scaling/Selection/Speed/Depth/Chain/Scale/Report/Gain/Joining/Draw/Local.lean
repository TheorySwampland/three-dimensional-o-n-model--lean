module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Step

/-! Backward propagation of local observations. A required symbol
uses its short history. An unneeded symbol integrates out at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter
open UniqueCFT.Report (Law)
open Trace (mass conditional joint)
open scoped Classical

namespace Experiment

variable {Ω B A I : Type} [Fintype Ω] [Fintype A] {n : ℕ}
    {P : Experiment Ω B A I n} {Q : Law Ω} {f g : Ω → ℝ}

def Agrees (P : Experiment Ω B A I n) (r : B → B → Prop) (D : Fin n → Prop)
    (i : ℕ) (x z : Ω) : Prop :=
  r (P.start x) (P.start z) ∧ ∀ j : Fin n, j.val < i → D j → P.mark j x = P.mark j z

def Closed (P : Experiment Ω B A I n) (r : B → B → Prop) (D : Fin n → Prop) : Prop :=
  ∀ j, D j → ∀ x z, P.Agrees r D j.val x z → P.short j x = P.short j z

def Local (P : Experiment Ω B A I n) (r : B → B → Prop) (D : Fin n → Prop)
    (i : ℕ) (f : Ω → ℝ) : Prop :=
  ∀ x z, P.Agrees r D i x z → f x = f z

variable {r : B → B → Prop} {D : Fin n → Prop} {i : Fin n}

omit [Fintype A] [Fintype Ω] in
theorem Agrees.next {x z u v : Ω} (h : P.Agrees r D i.val x z)
    (hu : P.key i.val u = P.key i.val x) (hv : P.key i.val v = P.key i.val z)
    (he : D i → P.mark i u = P.mark i v) : P.Agrees r D (i.val+1) u v := by
  obtain ⟨hu,hu'⟩ := P.key_eq.mp hu
  obtain ⟨hv,hv'⟩ := P.key_eq.mp hv
  refine ⟨by rw [hu,hv]; exact h.1,fun j hj hd => ?_⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji|hji
  · exact (hu' j hji).trans ((h.2 j hji hd).trans (hv' j hji).symm)
  have : j = i := Fin.ext hji
  subst j
  exact he hd

omit [Fintype A] [Fintype Ω] in
theorem Local.skip (hr : ∀ b, r b b) (hf : P.Local r D (i.val+1) f)
    (hi : ¬ D i) : P.Known i.val f := by
  intro x z he
  obtain ⟨hb,hw⟩ := P.key_eq.mp he
  apply hf
  refine ⟨by rw [hb]; exact hr _,fun j hj hd => hw _ ?_⟩
  have : j ≠ i := fun h => hi (h ▸ hd)
  omega

theorem Regular.step_local (h : P.Regular) (Q : Law Ω) (hr : ∀ b, r b b)
    (hd : P.Closed r D) (hg : P.Known (i.val+1) f) (hf : P.Local r D (i.val+1) f) :
    P.Local r D i.val (P.step Q i f) := by
  intro x z he
  by_cases hi : D i
  · have hs := hd i hi x z he
    refine sum_congr rfl fun b _ => ?_
    have hb : P.localRate Q i x b = P.localRate Q i z b := by rw [localRate,localRate,hs]
    by_cases h₀ : P.localRate Q i x b = 0
    · rw [← hb,h₀,zero_mul,zero_mul]
    obtain ⟨u,hu,hu',hu''⟩ := h.realize hg h₀
    obtain ⟨v,hv,hv',hv''⟩ := h.realize hg (hb ▸ h₀ : P.localRate Q i z b ≠ 0)
    rw [hb,hu'',hv'',hf u v (he.next hu hv (fun _ => hu'.trans hv'.symm))]
  have ht := Local.skip hr hf hi
  rw [h.step_fixed Q ht x,h.step_fixed Q ht z]
  exact hf _ _ (he.next rfl rfl fun h => (hi h).elim)

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
