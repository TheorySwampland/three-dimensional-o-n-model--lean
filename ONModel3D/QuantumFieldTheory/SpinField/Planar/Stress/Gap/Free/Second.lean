module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A real second derivative test along a line
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter
open scoped Topology

/-- A specified second derivative at zero, with the first derivative
specified on a neighborhood. -/
def Second (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ r in 𝓝 0, HasDerivAt f (g r) r) ∧ HasDerivAt g a 0

namespace Second

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem nonpos (h : Second f a) (hm : IsLocalMax f 0) : a ≤ 0 := by
  obtain ⟨g,hf,hg⟩ := h
  have he : deriv f =ᶠ[𝓝 0] g := hf.mono fun _ hd => hd.deriv
  have hd := he.deriv_eq.trans hg.deriv
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos (hd.symm ▸ hp) hm.deriv_eq_zero
    hf.self_of_nhds.continuousAt
  have hc : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm,hmin] with r hr hs
    exact le_antisymm hr hs
  have hz := hc.deriv.deriv_eq
  rw [hd] at hz
  simp at hz
  exact hp.ne' hz

theorem const (c : ℝ) : Second (fun _ => c) 0 :=
  ⟨fun _ => 0,Eventually.of_forall fun r => hasDerivAt_const r c,hasDerivAt_const _ _⟩

theorem add (hf : Second f a) (hg : Second g b) : Second (fun t => f t + g t) (a+b) := by
  obtain ⟨u,hu,h⟩ := hf
  obtain ⟨v,hv,h'⟩ := hg
  exact ⟨u+v,(hu.and hv).mono fun _ h => h.1.add h.2,h.add h'⟩

theorem sub (hf : Second f a) (hg : Second g b) : Second (fun t => f t - g t) (a-b) := by
  obtain ⟨u,hu,h⟩ := hf
  obtain ⟨v,hv,h'⟩ := hg
  exact ⟨u-v,(hu.and hv).mono fun _ h => h.1.sub h.2,h.sub h'⟩

theorem scale (hf : Second f a) (c : ℝ) : Second (fun t => c * f t) (c*a) := by
  obtain ⟨u,hu,h⟩ := hf
  exact ⟨fun t => c * u t,hu.mono fun _ h => h.const_mul c,h.const_mul c⟩

theorem reflect (hf : Second f a) : Second (fun t => f (-t)) a := by
  obtain ⟨u,hu,h⟩ := hf
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.neg_apply,id_eq,neg_zero] using! (continuous_id.neg.tendsto (0 : ℝ))
  refine ⟨fun t => -u (-t),?_,?_⟩
  · filter_upwards [hn.eventually hu] with t ht
    simpa only [Function.comp_def,mul_neg_one] using
      ht.comp t (hasDerivAt_id' t).neg
  · have hd : HasDerivAt u a (-(0 : ℝ)) := by rwa [neg_zero]
    simpa only [Function.comp_def,mul_neg_one,neg_neg] using!
      (hd.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg).neg

end Second

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
