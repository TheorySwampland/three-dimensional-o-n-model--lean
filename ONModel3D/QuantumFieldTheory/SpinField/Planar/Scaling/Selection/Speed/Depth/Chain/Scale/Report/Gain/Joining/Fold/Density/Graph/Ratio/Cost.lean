module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Origin
import Mathlib.Tactic.Positivity

/-! Combine the observed moment bounds with the nonzero reference limit to price the original numerator and inverse denominator at the same visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

open Reconcile.Projection (ShortRange)
open Actual.Ancestor.Shift.Scale (Bounded)
open Meet.Trajectory (layer)
open Network.Flow (Fit)
open Finset
variable {B G : ℝ} {J : ℕ → ℝ}

open Actual.Ancestor.Shift.Scale (constant positive)

theorem cost {V : Flow.Family → ℝ} (hV : Flow.Steady F.cost F.period_pos o V)
    (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hR : Meet.Trajectory.Growth l (fun s => layer (R s))) (h : Meet.BoundedCoeff l p)
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width)))
    (hn : V (F.gaugePair m 1) ≠ 0) (k : ℕ) (B : ℝ) :
    ∃ G ≥ (0:ℝ), ∀ᶠ s in l, ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ n ≥ k,
        let y := Read.word o u R p s n x a (F.gaugePair m 1)
        constantCoeff y ≠ 0 ∧ testNorm k 1 y⁻¹ ≤ exp (G*window w s) ∧
          testNorm k 1 (Read.word o u R p s n x a (F.gaugePair m 0)) ≤ exp (G*window w s) := by
  obtain ⟨A,hA,h₁⟩ := charge hw hJ hR h hf hp o u m k 0 B
  obtain ⟨D,hD,h₂⟩ := charge hw hJ hR h hf hp o u m k 1 B
  obtain ⟨C,hC,h₃⟩ := denominator hV hf hp hw hJ ho hn R B
  let H := fun s => exp (D*window w s) + C
  have hh : Bounded l w H := (positive l w hD).add (constant hw hC) hw
  have hI := hh.mul ((constant hw (show 0 ≤ (k:ℝ)+1 by positivity)).mul
    (((constant hw zero_le_one).add (hh.mul hh) hw).pow k))
  obtain ⟨G,hG,h₄⟩ := (positive l w hA).add hI hw
  refine ⟨G,hG,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄] with s h₀ h₁ h₂ h₃ a ha x hx n hn'
  obtain ⟨hy,hc⟩ := h₂ a ha x n
  have hi := inverse_bound (B := H s) hy
    (hc.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
    ((h₁ a ha x hx n hn').trans (le_add_of_nonneg_right hC))
  exact ⟨hy,hi.trans ((le_add_of_nonneg_left (Real.exp_pos _).le).trans h₃.2),
    (h₀ a ha x hx n hn').trans ((le_add_of_nonneg_right ((apply_nonneg ..).trans hi)).trans h₃.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
