module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Removal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A limit tested on a compact annulus passes to the full
symmetric response. The separation cutoff is fixed while exhausting
the annulus and shrinking the antipodal smoothing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def annular (F : PairField) (d s ε n ρ : ℝ) :=
  s ^ (3 / 2 : ℝ) *
    ∫ z, outside ε z * slope F d (s ^ (-(d / 2))) z (localized n ρ z)

def Matches (u : Ultrafilter ℕ) (q : ℕ → ℝ → ℝ → ℝ) (F : PairField) (d : ℝ) : Prop :=
  ∀ z ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] z) → ∀ δ > 0,
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ i in u,
      dist (q i (y i).1 (y i).2) (annular F d z.2 ε n ρ) < δ

variable {F : PairField} {D : ℝ → Point 2 → ℝ} {d U s ε δ : ℝ}

theorem Variation.annular_close (h : Variation F d) (hr : Reflects F d)
    (hp : SphericalPair (constantKernel F) D d U) (hs : 0 < s) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ ρ > 0,
      dist (annular F d s ε n ρ) (separated F d s ρ ε) < δ := by
  let T := s ^ (-(d / 2))
  have hT : 0 < T := rpow_pos_of_pos hs _
  obtain ⟨G, hi, hl, he⟩ := h.outside_bound hT hε
  have ht := hl.const_mul (s ^ (3 / 2 : ℝ))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hδ] with n hn ρ hρ
  have h₁ := exchange_integrable hr hp hT hρ (outside_measurable ε) (outside_mem ε)
  have hm := (outside_measurable ε).aestronglyMeasurable.mul
    (slope_measurable (h.plane _ hT _ hρ n) (h.section_measurable _ hT _ hρ n))
  have h₂ := (hi n).mono' (h₁.aestronglyMeasurable.sub hm) (he n ρ hρ)
  have h₃ : Integrable (fun z => outside ε z * slope F d T z (localized n ρ z)) := by
    refine (h₁.sub h₂).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, sub_sub_cancel, Pi.mul_apply]
  rw [dist_comm, Real.dist_eq, separated, annular, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < s ^ (3 / 2 : ℝ)), ← integral_sub h₁ h₃, ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hi n) (he n ρ hρ))
    (by positivity)).trans_lt hn

theorem Matches.approximates {u : Ultrafilter ℕ} {q : ℕ → ℝ → ℝ → ℝ}
    (ha : Matches u q F d) (h : Variation F d) (hr : Reflects F d)
    (hp : SphericalPair (constantKernel F) D d U) : Approximates u q F d := by
  intro z hz y hy δ hδ
  have h₃ : 0 < δ / 3 := by positivity
  filter_upwards [ha z hz y hy _ h₃, separated_close hr hp hz.2 h₃, self_mem_nhdsWithin]
    with ε he hs hε
  obtain ⟨n, hn, hn'⟩ := (he.and (h.annular_close hr hp hz.2 hε h₃)).exists
  filter_upwards [hn, self_mem_nhdsWithin] with ρ hρ hp'
  filter_upwards [hρ] with i hi
  refine (dist_triangle _ (annular F d z.2 ε n ρ) _).trans_lt ?_
  refine (add_lt_add hi ((dist_triangle _ (separated F d z.2 ρ ε) _).trans_lt
    (add_lt_add (hn' _ hp') (hs _ hp')))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
