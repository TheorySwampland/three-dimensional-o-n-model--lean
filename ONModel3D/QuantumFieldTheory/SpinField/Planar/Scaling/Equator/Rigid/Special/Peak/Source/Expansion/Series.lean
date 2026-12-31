module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A real power series with a uniform bound on all coefficients
at the working scale. The coefficients can depend on the lattice
and on the aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter Real Set
open scoped Topology

def Series (K : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ n, |c n| ≤ K) ∧ ∀ t : ℝ, |t| < 1 → HasSum (fun n => c n * t^n) (f t)

variable {K B r : ℝ} {f g : ℝ → ℝ}

theorem Series.nonneg (h : Series K f) : 0 ≤ K :=
  (abs_nonneg _).trans (h.choose_spec.1 0)

theorem Series.mono (h : Series K f) (he : K ≤ B) : Series B f :=
  ⟨_,fun n => (h.choose_spec.1 n).trans he,h.choose_spec.2⟩

theorem Series.add (h : Series K f) (hg : Series B g) : Series (K+B) (fun t => f t + g t) := by
  obtain ⟨c,hc,ht⟩ := h
  obtain ⟨d,hd,hs⟩ := hg
  refine ⟨fun n => c n + d n,fun n => (abs_add_le ..).trans (add_le_add (hc n) (hd n)),?_⟩
  intro t h
  simpa only [add_mul] using (ht t h).add (hs t h)

theorem Series.sub (h : Series K f) (hg : Series B g) : Series (K+B) (fun t => f t - g t) := by
  obtain ⟨c,hc,ht⟩ := h
  obtain ⟨d,hd,hs⟩ := hg
  refine ⟨fun n => c n - d n,fun n => (abs_sub ..).trans (add_le_add (hc n) (hd n)),?_⟩
  intro t h
  simpa only [sub_mul] using (ht t h).sub (hs t h)

theorem Series.scale (h : Series K f) (r : ℝ) : Series (|r| * K) (fun t => r*f t) := by
  obtain ⟨c,hc,ht⟩ := h
  refine ⟨fun n => r*c n,fun n => ?_,fun t h => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc n) (abs_nonneg _)
  simpa only [mul_assoc] using (ht t h).mul_left r

theorem Series.congr (h : Series K f) (he : ∀ t, |t| < 1 → f t = g t) : Series K g :=
  ⟨_,h.choose_spec.1,fun t ht => he t ht ▸ h.choose_spec.2 t ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
