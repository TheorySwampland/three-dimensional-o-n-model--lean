module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Cut
import Mathlib.Tactic.Ring

/-! Resolve a compact test after masking into a finite list of
compact tests, each supported in one small closed interval of time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory
open scoped Topology

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.Field.CorrelationFunction

variable {Q : FieldLaw 2} {K : Kernel 2} {m L : ℕ} {w : ℝ} {f : RealTest}

def spot (i : Fin m) (w a : ℝ) (n j : ℕ) (t : ℝ) :=
  (period m:ℝ) * bump (speed (period m) w n * (t-a) - 3 * (track i n j:ℝ))

theorem spot_smooth (i : Fin m) (w a : ℝ) (n j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (spot i w a n j) :=
  contDiff_const.mul (smooth_bump.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const))

def piece (i : Fin m) (w a : ℝ) (e : Fin 3) (n j : ℕ) (f : RealTest)
    (hf : HasCompactSupport ⇑f) : RealTest :=
  (hf.mul_left (f := fun x : Point 2 => spot i w a n j (x e))).toSchwartzMap
    (((spot_smooth i w a n j).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) e)).mul (f.smooth _))

theorem piece_support (i : Fin m) (w a : ℝ) (e : Fin 3) (n j : ℕ)
    (hf : HasCompactSupport ⇑f) :
    tsupport ⇑(piece i w a e n j f hf) ⊆ tsupport ⇑f :=
  tsupport_mul_subset_right (f := fun x : Point 2 => spot i w a n j (x e)) (g := ⇑f)

theorem piece_time (i : Fin m) (hw : 0 < w) (a : ℝ) (e : Fin 3) (n j : ℕ)
    (hf : HasCompactSupport ⇑f) :
    ∀ x ∈ tsupport ⇑(piece i w a e n j f hf),
      x e ∈ interval a (speed (period m) w n) (track i n j) := by
  let f₀ : Point 2 → ℝ := fun x => x e
  suffices tsupport ⇑(piece i w a e n j f hf) ⊆
      f₀ ⁻¹' interval a (speed (period m) w n) (track i n j) from fun _ hx => this hx
  refine closure_minimal (fun x hx => ?_) (isClosed_Icc.preimage (continuous_apply e))
  change spot i w a n j (x e) * f x ≠ 0 at hx
  unfold spot at hx
  have hp := bump_ne (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).2
  exact (mem_interval (speed_pos (period_pos m) hw n)).mpr ⟨hp.1.le,hp.2.le⟩

def times (n : ℕ) := Finset.range (2 * reach n + 1)

theorem split (i : Fin m) (w a : ℝ) (e : Fin 3) (n : ℕ) (hf : HasCompactSupport ⇑f) :
    cut (period m) w a (phase i) e n f hf =
      ∑ j ∈ times n, piece i w a e n j f hf := by
  apply SchwartzMap.ext
  intro x
  rw [sum_apply]
  change mask (period m) w a (phase i) n (x e) * f x =
    ∑ j ∈ times n, spot i w a n j (x e) * f x
  rw [mask,comb,Finset.mul_sum,Finset.sum_mul,times]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spot,track_eq]
  congr 3
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
