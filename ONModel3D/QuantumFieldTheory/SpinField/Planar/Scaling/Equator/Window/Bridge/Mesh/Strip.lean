module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the clock over the forbidden region before testing its
upper tail. The coarser partition need not coincide with any of
the small cells of the sampling plan. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open MeasureTheory Finset
open NonGaussian.Relative (Clock)
open NonGaussian.NearLeg (finite_power)

variable {Ω : Type} [MeasurableSpace Ω] {m : ℕ} {K X Y : ℝ}

theorem strip (F : Clock Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (V : Finset Site) (cell : Site → Site) (hm : 0 < m)
    (hb : ∀ z ∈ V.image cell, F.power μ (tile V cell z) m ≤ K * Y^m)
    (hc : ((V.image cell).card:ℝ) ≤ X) (hk : 0 ≤ K) (hy : 0 ≤ Y) :
    F.power μ V m ≤ X * K * (X * Y)^m := by
  let S := V.image cell
  let g := fun z h => F.spent (tile V cell z) h ^ m
  have hi (z) (_ : z ∈ S) : Integrable (g z) μ := F.integrable_power μ _ m
  have hx := (Nat.cast_nonneg _).trans hc
  have hp (h : Ω) : F.spent V h ^ m ≤ (S.card:ℝ)^m * ∑ z ∈ S, g z h := by
    have he : F.spent V h = ∑ z ∈ S, F.spent (tile V cell z) h :=
      (sum_fiberwise_of_maps_to (g := cell) (fun _ hi => mem_image_of_mem cell hi)
        (fun i => F.w i h)).symm
    rw [he]
    exact finite_power (fun _ _ => F.nonneg _ h) hm
  refine (integral_mono (F.integrable_power μ V m)
    ((integrable_finsetSum S hi).const_mul ((S.card:ℝ)^m)) hp).trans ?_
  rw [integral_const_mul,integral_finsetSum _ hi]
  have hh := sum_le_sum (s := S) fun z hz => hb z hz
  rw [sum_const,nsmul_eq_mul] at hh
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc m)
    (hh.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
    (sum_nonneg fun _ _ => F.power_nonneg ..) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
