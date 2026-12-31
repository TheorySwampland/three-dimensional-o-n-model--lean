module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Translation.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The report estimate for the unsmoothed tensor passes to the
actual trajectory at the same velocity and with the same error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation

open Critical NonGaussian Stress.Fixed MeasureTheory
open Selection.Observation.Estimate
open Discrete.Cover (Layout Sizes horizon box_le wordRadius)
open Discrete (Raw)
open Equator.Trace
open Ward.Stream (word soft extend reading Experiment)
open Ward.Blur (wordField wordWindow)
open Construction.Response (mesh)

variable {n N m r M k ℓ : ℕ} {a : Spacing} {x : Fin n → Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw} {B h u w Z E : ℝ}

theorem average_error (f : Site → ℝ) {g : ℝ}
    (he : ∀ z ∈ box ℓ, |Z * (f z - g)| ≤ E) :
    |Z * (((box ℓ).card:ℝ)⁻¹ * ∑ z ∈ box ℓ, f z - g)| ≤ E := by
  have hp : 0 < ((box ℓ).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,Construction.Displacement.origin_mem _⟩)
  have hh : Z * (((box ℓ).card:ℝ)⁻¹ * ∑ z ∈ box ℓ, f z - g) =
      ((box ℓ).card:ℝ)⁻¹ * ∑ z ∈ box ℓ, Z * (f z - g) := by
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      mul_left_comm ((box ℓ).card:ℝ)⁻¹,mul_sub ((box ℓ).card:ℝ)⁻¹,inv_mul_cancel_left₀ hp.ne']
  rw [hh,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum he)) (inv_pos.mpr hp).le).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hp.ne']

theorem gradient_estimate (hν : IsFreeBoundaryState betaChi ν)
    (hu : Construction.Mesh.Local ν U k B) (hs : ∀ ω, (U ω).IsSymm) {B' : ℝ} {k' : ℕ}
    (hv : Construction.Mesh.Local ν (Discrete.Change.smooth ℓ U) k' B')
    (l : Fin n → Fin 2) (hn : 0 < n)
    (s : Sizes a u h m) (p : Layout m (wordRadius a h) (horizon a u) x)
    (hr : 3*r ≤ m) (hℓ : ℓ ≤ m) (hl : u^3/4 < a.val*r)
    (hab : a.val ≤ (mesh N).val) (hba : (mesh N).val ≤ 2*a.val)
    (hb : (mesh N).val ≤ 1) (hw : 128*w ≤ (mesh N).val*m) (hw₀ : 0 ≤ w)
    (he : ∀ {A : Discrete.Common.Stokes.Potential}, Experiment N m (horizon a u) w u x A →
      |Z * (reading ν (mesh N) U l x (horizon a u) A - velocity ν l x)| ≤ E) :
    |Z * (Tail.gradient ν a (Discrete.Change.smooth ℓ U) l
      (wordWindow a m (horizon a u) p.pos hn h r) x - velocity ν l x)| ≤ E := by
  have hh := Discrete.Cover.Interpolation.word_room s
  rw [Ward.Stream.word_reading hν hv (Discrete.Change.smooth_symmetric hs ℓ) p hh
    s.cells hr hn l (mesh N),Ward.Stream.main,
    average_reading hν hu hs hv l p hh hr hℓ (mesh N)]
  apply average_error
  intro z hz
  exact he (experiment_shift s p hh hr hl hab hba hb hw hw₀ (box_le hℓ hz))

theorem word_bound (a : Spacing) (h : ℝ) (hr : 3*r ≤ m)
    (hx : ∀ i, a.val * ‖x i‖ ≤ B) (j : Fin 3) (y : Site) :
    |wordField a h r x j y| ≤ 12*n*B := by
  have hh := Ward.Blur.triple_le (f := Ward.flow a (wordRadius a h) x j) (c := 0)
    (K := 12*n*B) (y := y) hr (fun z _ => by
      rw [zero_sub,abs_neg]
      exact Discrete.Cover.flow_bound _ _ _ _ hx)
  rwa [zero_sub,abs_neg] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation
