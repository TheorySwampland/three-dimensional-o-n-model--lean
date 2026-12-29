module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Graph.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinate changes of the curved shoulders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Graph

open Set

variable {f g : ℝ → ℝ} {K L a x : ℝ}

theorem regular_add (hf : Shoulder.Regular .curved K L a f x) (c : ℝ) :
    Shoulder.Regular .curved K L a (fun u => f u+c) x := by
  obtain ⟨p,h⟩ := hf
  refine ⟨p,h.slope,?_⟩
  intro s hs t ht
  simpa only [add_sub_add_right_eq_sub] using h.error s hs t ht

theorem regular_neg (hf : Shoulder.Regular .curved K L a f x) :
    Shoulder.Regular .curved K L a (fun u => -f u) x := by
  obtain ⟨p,h⟩ := hf
  refine ⟨fun t => -p t,⟨fun t ht => (abs_neg _).le.trans (h.slope t ht),?_⟩⟩
  intro s hs t ht
  rw [show -f (x+t) - -f (x+s) - -p s*(t-s) = -(f (x+t) - f (x+s) - p s*(t-s)) by ring,abs_neg]
  exact h.error s hs t ht

theorem regular_flip (hf : Shoulder.Regular .curved K L a f x) :
    Shoulder.Regular .curved K L a (fun u => f (-u)) (-x) := by
  obtain ⟨p,h⟩ := hf
  have neg {s : ℝ} (hs : s ∈ Icc (-a) a) : -s ∈ Icc (-a) a :=
    ⟨neg_le_neg hs.2,by linarith only [hs.1]⟩
  refine ⟨fun t => -p (-t),⟨fun t ht => (abs_neg _).le.trans (h.slope _ (neg ht)),?_⟩⟩
  intro s hs t ht
  have he := h.error _ (neg hs) _ (neg ht)
  rw [show -t - -s = -(t-s) by ring,← neg_mul_eq_mul_neg,show (-(t-s))^2 = (t-s)^2 by ring] at he
  simpa only [neg_add,neg_neg,neg_mul] using he

theorem regular_congr (hf : Shoulder.Regular .curved K L a f x)
    (he : ∀ u ∈ Icc (x-a) (x+a), f u = g u) : Shoulder.Regular .curved K L a g x := by
  obtain ⟨p,h⟩ := hf
  refine ⟨p,h.slope,?_⟩
  have e {t : ℝ} (ht : t ∈ Icc (-a) a) : f (x+t) = g (x+t) :=
    he _ ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  intro s hs t ht
  simpa only [e hs,e ht] using h.error s hs t ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Graph
end
