module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Translate
import Mathlib.Tactic.Ring

/-! The spin contribution to the weighted curl. The constant part of
a marked coefficient cancels before estimation. Only first differences
of that coefficient and of the other magnetic tests remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Difference (step delta)
open StatisticalMechanics.PhaseDiagram (continuous_spin)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}
    (B : Finset Site) (W : Fin n → Site → ℝ) (l : Fin n → Fin 2)

theorem continuous_leg (k : Fin n) : Continuous (leg B W l k) := by
  refine continuous_finsetSum _ fun y _ => continuous_const.mul ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) (l k)).continuous.comp (continuous_spin 2 y)

theorem continuous_packet : Continuous (packet B W l) :=
  continuous_finsetProd _ fun i _ => continuous_leg B W l i

theorem continuous_background (k : Fin n) : Continuous (background B W l k) :=
  continuous_finsetProd _ fun i _ => continuous_leg B W l i

theorem signal_delta (hν : IsFreeBoundaryState betaChi ν) (k : Fin n) (i : Fin 3) (y : Site) :
    |delta i (signal ν B W l k) y| ≤ size ν (difference i (background B W l k)) := by
  let X : Observable := fun σ => (σ 0).val (l k)
  have hc : Continuous X :=
    (EuclideanSpace.proj (𝕜 := ℝ) (l k)).continuous.comp (continuous_spin 2 0)
  have hx : MemLp X 2 ν.toMeasure := hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hsize : size ν X ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    rw [one_pow]
    refine (integral_mono hx.integrable_sq (integrable_const (1 : ℝ)) fun σ => ?_).trans_eq
      (by simp)
    have hb : |X σ| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ _).trans_eq (mem_sphere_zero_iff_norm.mp (σ 0).property)
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have he : signal ν B W l k = read ν X (background B W l k) := by
    funext z
    unfold signal read
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change (σ z).val (l k) * _ = (σ (z + 0)).val (l k) * _
    rw [add_zero]
  rw [he, delta_read hν hc.measurable hx (continuous_background B W l _)]
  exact (read_bound hν hc.measurable hx
    (continuous_difference (continuous_background B W l _) _) _).trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) hsize)

/-- Two one-step variations. At a support boundary the missing site
has weight zero. -/
def jump (f : Site → ℝ) (i : Fin 3) (y : Site) : ℝ :=
  |f (y + step i) - f y| + |f (y - step i) - f y|

def bracket (f g : Site → ℝ) (i j : Fin 3) (y : Site) :=
  delta i (fun z => f z * delta j g z) y - f y * delta i (delta j g) y

theorem bracket_le (f g : Site → ℝ) (i j : Fin 3) (y : Site)
    {C : ℝ} (h : ∀ z, |delta j g z| ≤ C) :
    |bracket f g i j y| ≤ jump f i y * C := by
  have he : bracket f g i j y =
      (f (y + step i) - f y) * delta j g (y + step i) -
      (f (y - step i) - f y) * delta j g (y - step i) := by
    simp only [bracket, delta]
    ring
  rw [he, jump, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
    rw [abs_mul] <;> exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

def term (k : Fin n) (i : Fin 3) (y : Site) :=
  jump (fun z => if z ∈ B then W k z else 0) i y

def price (ν : ProbabilityMeasure (SpinConfiguration 2)) (i j : Fin 3) (y : Site) :=
  ∑ k, term B W k i y * size ν (difference j (background B W l k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
