module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Approach
import Mathlib.Tactic.Linarith

/-! Recovering the finite-cutoff totals from their scalar integrals and conversely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak

open MeasureTheory Module Finset Filter
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open Network.Flow.Joint.Density.Annulus (Total total total_spec)
open QFTInfra.Foundation (radius)
open Stress.Geometry (continuous_radius radius_smul)
open scoped Topology Classical


variable {J : Type} [CommRing J] [Algebra ℝ J]
    {f g : ℕ → Vector → J} {x y : J} {s t : Set Vector}

variable {v : ℕ → J}

theorem approach_iff (ht : ∀ᶠ n in atTop, Total s (f n) (v n)) :
    Approach s f x ↔ ∀ μ : Dual ℝ J, Tendsto (fun n => μ (v n)) atTop (𝓝 (μ x)) := by
  constructor
  · intro h μ
    refine (h μ).2.congr' ?_
    filter_upwards [ht] with n hn using (hn μ).2.symm
  intro h μ
  exact ⟨ht.mono fun _ hn => (hn μ).1,(h μ).congr' (ht.mono fun _ hn => (hn μ).2)⟩

theorem sub {f g : Vector → J} (hf : Total s f x) (hg : Total s g y) :
    Total s (fun z => f z - g z) (x-y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using add hf (left hg (-1))

theorem indicator {f : Vector → J} (hf : Total s f x) (hs : MeasurableSet s) :
    Total Set.univ (s.indicator f) x := by
  intro μ
  have he : (fun z => μ (s.indicator f z)) = s.indicator (fun z => μ (f z)) := by
    funext z
    by_cases hz : z ∈ s <;> simp [hz]
  rw [he,integrableOn_univ,Measure.restrict_univ,integrable_indicator_iff hs,integral_indicator hs]
  exact hf μ

theorem Approach.indicator (hf : Approach s f x) (hs : MeasurableSet s) :
    Approach Set.univ (fun n => s.indicator (f n)) x := by
  intro μ
  have he (n) : (fun z => μ (s.indicator (f n) z)) = s.indicator (fun z => μ (f n z)) := by
    funext z
    by_cases hz : z ∈ s <;> simp [hz]
  simp only [he,integrableOn_univ,Measure.restrict_univ,integrable_indicator_iff hs,integral_indicator hs]
  exact hf μ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak
end
