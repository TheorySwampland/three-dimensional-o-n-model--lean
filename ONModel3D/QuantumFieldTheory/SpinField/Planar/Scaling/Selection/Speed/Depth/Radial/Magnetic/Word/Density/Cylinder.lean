module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Series.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import Mathlib.Tactic.Positivity

/-! Test a stationary functional on a genuine finite cylinder. The
strong norm of a bounded local probe costs a fixed polynomial in its
radius, while the first moment is its exact physical mean absolute value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Reference Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment times)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Local.Control renaming Bound → RegularBound
open Insertion (moment moment_nonneg moment_zero moment_add moment_product moment_step)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
open Meet.Restart.Layer (supported_regular law_integral)
open Meet.Terminal (evaluate_word)
open Moment (size)
variable {S : Finset Site} {n : ℕ}

def cylinder (hk : K.push q = q) (f : (↥S → A) → ℝ) : regular hk :=
  ⟨(Hilbert.tests q).expand S f,by
    obtain ⟨N,hN⟩ := cubes.cover S
    exact supported_regular hk (N := N) ((source hk).localize_expand hN f)⟩

theorem cylinder_one (f : (↥S → A) → ℝ) :
    moment 1 (cylinder hk f) = ∑ x, entries q S x * |f x| := by
  rw [one]
  have he := Meet.Erase.expand_law hk S (fun x => |f x|)
  rw [law_integral] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [evaluate_word q S f,evaluate_word q S (fun x => |f x|)] with y hy hz
  change |((Hilbert.tests q).expand S f) y| = _
  rw [hy,hz]
  rfl

theorem cylinder_moment (p : ℕ) {f : (↥S → A) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    moment p (cylinder hk f) ≤ 1 := by
  have he : eLpNorm (cylinder hk f).val p q.toMeasure ≤ 1 := by
    have hh : ∀ᵐ y ∂q.toMeasure, ‖(cylinder hk f).val y‖ ≤ 1 := by
      filter_upwards [evaluate_word q S f] with y hy
      change ‖((Hilbert.tests q).expand S f) y‖ ≤ 1
      rw [hy,Real.norm_eq_abs]
      exact hf _
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,ENNReal.ofReal_one] using
      eLpNorm_le_of_ae_bound (p := p) (Lp.memLp _).aestronglyMeasurable hh
  rw [moment,← toReal_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top he).trans_eq ENNReal.toReal_one

theorem cylinder_size (hs : S ⊆ box n) (k : ℕ) {p : ℕ} (hp : 2 ≤ p)
    {f : (↥S → A) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    size hk k p (cylinder hk f).val ≤ (4*2^k)*stageWeight (k+1) n := by
  have h : Insertion.Supported (cubes.box (n+1)) (cylinder hk f) :=
    (source hk).localize_expand hs f
  exact (Insertion.Variation.local_size hp h).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (weight_nonneg ..)
      (cylinder_moment _ hf)) (by positivity))

theorem probe {L : Module.Dual ℝ (regular hk)} (hL : L ∈ space hk) :
    ∃ d, ∀ k, ∃ C ≥ (0:ℝ), ∃ B ≥ (0:ℝ), ∃ D, ∀ n, ∀ S ⊆ box n, ∀ t,
      ∀ f : (↥S → A) → ℝ, (∀ x, |f x| ≤ 1) →
      stageWeight k t * |L (cylinder hk f)| ≤
        C * (stageWeight (k+d) t * ∑ x, entries q S x * |f x|) + B * stageWeight D n := by
  change Trade (fun _ x => ‖L x‖) at hL
  obtain ⟨d,hd⟩ := hL
  refine ⟨d,fun k => ?_⟩
  obtain ⟨C,hC,g,⟨i,p,hp,B,hB,h⟩,he⟩ := hd k
  refine ⟨C,hC,B*(4*2^i),by positivity,i+1,fun n S hS t f hf => ?_⟩
  have hh := he t (cylinder hk f)
  simp only [Real.norm_eq_abs,cylinder_one] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  rw [mul_assoc B]
  exact (h _).trans (mul_le_mul_of_nonneg_left (cylinder_size hS i hp hf) hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
