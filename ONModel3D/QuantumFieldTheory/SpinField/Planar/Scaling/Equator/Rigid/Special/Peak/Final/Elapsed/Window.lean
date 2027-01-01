module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Integral
import Mathlib.Tactic.Positivity

/-! Integration through the annular cutoff on a compact
parameter space. A lower curvature bound gives a common
radius for every time shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Elapsed

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}
variable {n m : ℝ} {K : Set (Point 2)}
    {A : Type*} [TopologicalSpace A]

open Seam (P k B)

def mask (n s : ℝ) (x : Point 2) := Source.Cap.window n (atPoint s x)

def holds (K : Set (Point 2)) (n s : ℝ) := ∀ x, mask n s x ≠ 0 → x ∈ K

theorem compact (n : ℝ) (hm : 0 < m) :
    ∃ K : Set (Point 2), IsCompact K ∧ ∀ s ≥ m, holds K n s := by
  obtain ⟨H⟩ := window_bound n
  refine ⟨Metric.closedBall 0 (H.R / √m),isCompact_closedBall ..,fun s hs x hz => ?_⟩
  have hb := (Source.Diagonal.active_radius H hz).2
  rw [atPoint,norm_smul,norm_neg,Real.norm_of_nonneg (sqrt_nonneg _)] at hb
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ (sqrt_pos.mpr hm),mul_comm]
  exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hs) (norm_nonneg _)).trans hb

theorem restrict (he : holds K n s) (f : Point 2 → ℝ) :
    (∫ x, mask n s x*f x) = ∫ x in K, mask n s x*f x := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  rw [show mask n s x = 0 from by_contra fun hv => hx (he x hv),zero_mul]

theorem continuous_mask (n : ℝ) {s : A → ℝ} {x : A → Point 2} (hs : Continuous s)
    (hx : Continuous x) : Continuous (fun a => mask n (s a) (x a)) :=
  (Source.Cap.window_smooth n).continuous.comp (hs.sqrt.neg.smul hx)

theorem integrate [CompactSpace A] [FirstCountableTopology A] (n : ℝ) {s : A → ℝ} (hs : Continuous s) (hm : 0 < m)
    (hp : ∀ a, m ≤ s a) {f : A → Point 2 → ℝ}
    (hc : ∀ K : Set (Point 2), IsCompact K → Continuous (fun p : A × K => f p.1 p.2)) :
    Continuous (fun a => ∫ x, mask n (s a) x * f a x) := by
  obtain ⟨K,hK,h⟩ := compact n hm
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hi := Continuity.integrate (μ := volume) (f := fun a x => mask n (s a) x * f a x)
    hK ((continuous_mask n (hs.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd)).mul (hc K hK))
  exact hi.congr fun a => (restrict (h _ (hp a)) _).symm

theorem continuous_duration {s : A → ℝ} {x : A → Point 2}
    (hs : Continuous s) (hx : Continuous x) (hp : ∀ a, 0 ≤ s a) :
    Continuous (fun a => log (D (s a) (x a))) := by
  have hq : Continuous (fun a => Q (s a) (x a)) :=
    hs.mul ((Equator.Quiet.Sphere.smooth_radius.continuous.div_const _).comp hx)
  exact (continuous_const.add hq).log (fun a => (D_pos (hp a) _).ne')

end Elapsed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
