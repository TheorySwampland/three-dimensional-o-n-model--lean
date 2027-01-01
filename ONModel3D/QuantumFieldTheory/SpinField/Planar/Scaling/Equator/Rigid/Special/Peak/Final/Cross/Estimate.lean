module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Cross.Contract
import Mathlib.Tactic.Ring

/-! The time derivative of the central response differs
from the physical moment derivative by a Ward residual and
one separated derivative at the outer edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Cross

variable {F : Frame} {A : Observable} {u : ℝ}

open Equator.Quiet.Profile.Transport.Ward (special variation)
open Source.Lattice (Window)

variable {w : Window} {B D E M ε : ℝ} {W ω a : Point 2 → ℝ}

theorem decomposed
    {b : Point 2} {t C v : ℝ} {h : Point 2 → ℝ}
    {f g d j p q k l : ℝ → Point 2 → ℝ}
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (ha : IsBoundedObservable A)
    (hf : Curve f g) (hd : Curve d j) (hp : Curve p q) (hk : Curve k l)
    (h₀ : p 0 = f t) (h₁ : q 0 = d t) (h₂ : k 0 = g t) (h₃ : l 0 = j t)
    (hw : Variation.Estimate F w B D E M ε) (ht : Variation.Data F B D E M W ω a)
    (hm : HasDerivAt (moment F w b W ω a) v 0)
    (hh : Measurable h) (hi : Integrable h) (hz : ∀ x, h x * cut w.u x = 0)
    (hc : ∀ y, h y ≠ 0 → |remote F p (fun r => center F w.u A (p r)) y| ≤ C)
    (he : ∀ r, p r = F.source W (ω+r • a))
    (hi' : ∀ r, center F w.u A (p r) = F.insert w.u 0 (p r) (ω+r • a))
    (hs : ∀ r i, Integrable (Equator.Quiet.Profile.Transport.Ward.variation F (special i) (p r) (ω+r • a)))
    (hu : ∀ r x, k r x = (∑ i, b i * Equator.Quiet.Profile.Transport.Ward.variation F (special i) (p r) (ω+r • a) x) + h x) :
    ∃ e, HasDerivAt (fun r => first F w.u A (f r) (d r)) (v+e) t ∧
      |e| ≤ (∑ i, |b i|) * ε + (∫ y, |h y|)*C := by
  obtain ⟨e,hd₁,he₁⟩ := contracted hw ht hm
  obtain ⟨e',hd₂,he₂⟩ := outside_estimate hρ hp (center_tangent hρ hA ha hp w.u) hh hi hc
  have heq (r : ℝ) : first F w.u A (p r) (k r) =
      totalMark F w b W ω a r + cov F (p r) (center F w.u A (p r)) (F.field h) := by
    have hprep : Prepared F w.u A (p r) := by
      simpa only [zero_add] using Prepared.of_curve (translated hp r) hρ hA ha w.u
    exact split_mark hprep (he r) (hi' r) (hk.integrated r).1 hi hz (hs r) (hu r)
  refine ⟨e+e',switch hρ hA ha hf hd hp hk w.u t h₀ h₁ h₂ h₃ ?_,
    (abs_add_le ..).trans (add_le_add he₁ he₂)⟩
  rw [funext heq,← add_assoc]
  exact hd₁.add hd₂

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
