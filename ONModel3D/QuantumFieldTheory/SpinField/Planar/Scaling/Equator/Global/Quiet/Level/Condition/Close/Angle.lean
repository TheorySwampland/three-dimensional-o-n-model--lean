module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Amplitude.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Limit

/-! The inside state for the angular lattice. The comparison at
fixed volume is uniform for all sufficiently fine digit tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open MeasureTheory Filter UniqueCFT.Entropy
open Equator.Prior.Square (shannon information_limit fits_fine)
open Equator.Prior.Volume (Config haar Weight integrable measurable_cell)
open Equator.Prior.Amplitude.Schmidt (sum_cells)
open Equator.Prior (flat)
open Equator.Loop.Time.Light
open Equator.Plane (layer data block block_mono block_union block_disjoint)
open Amplitude (Mirror weight_cell)

def variation (u v : Weight) (S : Finset Site) :=
  ∫ σ, |u.dens S σ - v.dens S σ| ∂haar

theorem variation_triangle (u v w : Weight) (S : Finset Site) :
    variation u w S ≤ variation u v S + variation v w S := by
  have hi (u v : Weight) : Integrable (fun σ => |u.dens S σ - v.dens S σ|) haar :=
    (integrable ((u.continuous_dens S).sub (v.continuous_dens S)) haar).abs
  rw [variation,variation,variation,← integral_add (hi u v) (hi v w)]
  exact integral_mono (hi u w) ((hi u v).add (hi v w)) fun σ =>
    abs_sub_le (u.dens S σ) (v.dens S σ) (w.dens S σ)

variable {n : ℕ} (u v : Mirror n) {Z A B : Finset Sweep.Site} {ε : ℝ}

theorem variation_digit (k : ℕ) :
    ∑ p : UniqueCFT.Entropy.Pattern (block k Z), |UniqueCFT.Entropy.weight (data (Turn.ensemble u.law)) p -
      UniqueCFT.Entropy.weight (data (Turn.ensemble v.law)) p| ≤ variation u.law v.law (flat Z) := by
  have hi (w : Mirror n) := integrable (w.law.continuous_dens (flat Z)) haar
  have hh : Integrable (fun σ => |u.law.dens (flat Z) σ - v.law.dens (flat Z) σ|) haar :=
    ((hi u).sub (hi v)).abs
  rw [variation,← sum_cells (measurable_cell k Z) hh]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [weight_cell,weight_cell,← integral_sub (hi u).integrableOn (hi v).integrableOn]
  exact abs_integral_le_integral_abs

theorem angles (hz : Disjoint Z A) (hb : Disjoint (Z ∪ A) B) (hu : Z ∪ A ∪ B = layer n)
    (ha : A ⊆ layer n)
    (hν : Equator.Prior.cmi (Turn.ensemble u.law) (flat Z) (flat A) (flat B) < ε)
    (hμ : Equator.Prior.cmi (Turn.ensemble v.law) (flat Z) (flat A) (flat B) < ε)
    (ht : variation u.law v.law (flat (Z ∪ A)) ≤ ε) :
    ∀ᶠ k in atTop, Read.Align.Close (Strong.Region (block_mono (le_refl k) ha))
      (Wave.full (data (Turn.ensemble u.law)) (block k (layer n)))
      (Wave.full (data (Turn.ensemble v.law)) (block k (layer n))) (6 * √ε) := by
  have hl (w : Mirror n) := information_limit hz hb
    (fun D _ => fits_fine (Turn.ensemble_fits w.law (flat D)))
  filter_upwards [(hl u).eventually_lt_const hν,(hl v).eventually_lt_const hμ] with k h₁ h₂
  have ht' := (variation_digit u v (Z := Z ∪ A) k).trans ht
  have hd := block_disjoint k hb
  have he := congrArg (block k) hu
  simp only [hu,block_union] at h₁ h₂
  simp only [block_union] at hd he
  rw [block_union] at ht'
  exact finite (block_disjoint k hz) hd he _ h₁.le h₂.le ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
