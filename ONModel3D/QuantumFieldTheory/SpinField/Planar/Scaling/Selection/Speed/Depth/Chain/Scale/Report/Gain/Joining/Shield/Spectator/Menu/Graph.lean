module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Projection

/-! Hold the input and its normalization fixed and evaluate the magnetic
projection at a variable table. At the reference table the product recovers
the original clipped graph at every positive depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Slot (Mass scale)
open Letter.Period.Magnetic.Report (Replacement colors)
open Acceleration.Menu (Signal Size Fits clip wordGraph)
open Acceleration.Support (toSingle Space)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u γ Δ σ : ℝ}
    {θ : Wide} {m j i k : ℕ} {p : Flow.Pattern}
    (R : Replacement F u Δ σ) (Z : Fin 2 → Mass F u)

def mobileLeg (k : ℕ) (v : Table.Map F.Tone) (c : Fin 2) :=
  R.main k c v (R.first v Z) + R.residual k v (Z c)

theorem mobileLeg_analytic (k : ℕ) (c : Fin 2) :
    AnalyticAt ℝ (fun v => mobileLeg R Z k v c) R.base :=
  (Flow.analytic_apply (R.analytic_main k c)
    (Flow.analytic_apply R.analytic_first analyticAt_const)).add
      (Flow.analytic_apply (R.analytic_residual k) analyticAt_const)

variable (ℓ : ℕ) (s : Signal A F u Δ σ) (h : Slot.Room F u θ γ)
    (hs : Size F (scale F ℓ).val j i)
    (hf : Fits F u (scale F ℓ).val m j i p) (b : ℕ)

local notation "r" => Subtype.val (scale F ℓ)

def mobileGraph (k : ℕ) (v : Table.Map F.Tone) : Space F (r/2) r {0} :=
  (factor s j i b k)^p.size •
    toSingle r ((Acceleration.Menu.inner hs h hf).product θ h.fit.one h.upper
      (mobileLeg s.R (colors s.mark (s.input b)) k v ∘ p.color))

theorem mobileGraph_base (hk : k ≠ 0) :
    mobileGraph ℓ s h hs hf b k s.R.base =
      clip (r/2) r (wordGraph h p r m j i (s.vector j i b k)) := by
  rw [clipped_projected ℓ θ s h hs hf b hk]
  rfl

theorem mobileGraph_analytic (k : ℕ) :
    AnalyticAt ℝ (mobileGraph ℓ s h hs hf b k) s.R.base := by
  have hy : AnalyticAt ℝ (fun v => mobileLeg s.R (colors s.mark (s.input b)) k v ∘ p.color)
      s.R.base := analyticAt_pi_iff.mpr fun x =>
    mobileLeg_analytic s.R (colors s.mark (s.input b)) k (p.color x)
  have hg := ((Acceleration.Menu.inner hs h hf).product θ h.fit.one h.upper).analyticAt.comp hy
  exact (analyticAt_const (v := (factor s j i b k)^p.size)).smul (((toSingle (F := F) (u := r/2) r).analyticAt _).comp hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
