module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
import Mathlib.Tactic.Linarith

/-! The public mark has no auxiliary panels in its data. Both panels
are constructed on demand after fixing the height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report
open Filter
open scoped ENNReal


variable {ν : Channel.State} {d : Rate} {l n B q : ℕ} {M δ m K C E γ α : ℝ}
    {g : Problem n M δ m B} {Ω : Type} [MeasurableSpace Ω]

/-- Candidate region and its sampled true-spin subcollection, together
with the magnetic comparison at a single variable height. -/
structure Mark (g : Problem n M δ m B) (hδ : 0 < δ) (ν : Channel.State)
    (i : Fin n) (u : Fin n → ℝ) (p q : ℕ) (K C α : ℝ)
    (Ω : Type) [MeasurableSpace Ω] where
  ρ : ProbabilityMeasure Ω
  A : Ω → Finset Site
  W : Finset Site
  center : W ⊆ g.center i
  subset : ∀ ω, A ω ⊆ W
  avoids : g.Avoids hδ i ν ρ A q p K
  magnetic : ℝ → ℝ≥0∞
  substitute : ∀ t ∈ Set.Icc (0:ℝ) 1, (∫⁻ ω, gain g (boxSum ν B) i u t (A ω) ∂ρ.toMeasure) ≤
    magnetic t + ENNReal.ofReal ((m ^ α)⁻¹ / 2) *
      ENNReal.ofReal (g.budget (boxSum ν B) i (Function.update u i t) W)
  integrate : (∫⁻ t in Set.Icc (0:ℝ) 1, magnetic t) ≤
    ENNReal.ofReal ((m ^ α)⁻¹ / 2) * g.amount (boxSum ν B) i.val u + ENNReal.ofReal (C / m ^ 2)


theorem bounds (a : Bridge.Calibration ν E C γ) (d : Rate) (l q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ m : ℝ in atTop, ∀ {n B : ℕ} {M δ : ℝ} (g : Problem n M δ m B)
      (h : Range d l M δ m) {F α : ℝ}, 0 < n → 8*m ≤ (B : ℝ) → 2048 * d.C ^ 2 ≤ F →
      g.Setup ν d ((M*m^3)^d.p) (m^l) →
      (∀ i : Fin n, ∀ u ∈ cube (Fin n), ∃ (Ω : Type) (_ : MeasurableSpace Ω),
        Nonempty (Mark g h.positive ν i u (l*d.p+1) q K F α Ω)) →
      Bounds g (boxSum ν B) l α F := by
  filter_upwards [Problem.cross_le a d l q hk] with m hcross
  intro n B M δ g h F α hn ht hc hs hp
  have h1 : 1 ≤ F := by nlinarith [d.constant]
  constructor
  · exact fun u hu => ENNReal.ofReal_le_ofReal ((hs.initial hn hu).trans (h.initial hc))
  intro i u hu
  obtain ⟨Ω, inst, ⟨t⟩⟩ := hp i u hu
  refine ⟨Ω, inst, ⟨⟨t.ρ,t.A,t.avoids.measurable,t.W,t.center,t.subset,
    t.magnetic,t.substitute,t.integrate,?_⟩⟩⟩
  intro x hx
  let v := Function.update u i x
  have hv := update_mem hu i hx
  obtain ⟨L,R,hL,hR,hl,hr,el,er⟩ := hs.auxiliary i hv
  obtain ⟨h₁,h₂⟩ := g.bands h.positive i

  refine ⟨L,R,hL.1.trans h₁,hR.1.trans h₂,ENNReal.ofReal_le_ofReal (el.trans (h.error hc)),
    ENNReal.ofReal_le_ofReal (er.trans (h.error hc)),?_⟩
  exact (hcross g h hs.positive ht i v hv t.ρ t.A
    (fun ω => (t.subset ω).trans t.center) t.avoids L R hL hR hl hr).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h1 (sq_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
