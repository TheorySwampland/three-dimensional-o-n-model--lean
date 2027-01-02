module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius.Slice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Integrating the site cover preserves each local gap integral at its own scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius

open MeasureTheory Set Network.Volume
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {I J : Type} {κ : I → Type} [Fintype I] [Fintype J] [∀ i, Fintype (κ i)]
    {y : ∀ i, κ i → Point 2} {s : ∀ i, κ i → ℝ} {R : I → ℝ}
    {z : J → Point 2} {a : J → ℝ}

theorem Rooted.density_rooted (h : Rooted y R z a) (s : ∀ i, κ i → ℝ) {u : ℝ} (hu : 0 < u) :
    density (labels y) (labels s) u ≤
      27 * density (fun j => (1/3:ℝ) • z j) (fun j => (1/3:ℝ)*a j) u +
      ∑ i, (Ioc 0 (R i)).indicator (density (y i) (s i)) u := by
  have hm := mass_scale z a (show 0 < (1/3:ℝ) by norm_num) (3*u)
  rw [show (1/3:ℝ)*(3*u) = u by ring] at hm
  have hb := div_le_div_of_nonneg_right (h.mass_rooted s hu) (show 0 ≤ u^4 by positivity)
  rw [add_div,Finset.sum_div] at hb
  refine hb.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · rw [density,hm]
    ring
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : u ∈ Ioc 0 (R i)
  · rw [indicator_of_mem hi,indicator_of_mem hi,density]
  · rw [indicator_of_notMem hi,indicator_of_notMem hi,zero_div]

theorem Rooted.omega_rooted (h : Rooted y R z a) (ha : ∀ j, 0 < a j)
    (hs : ∀ i k, 0 < s i k) {D : ℝ} (hD : 0 ≤ D) :
    omega (labels y) (labels s) D ≤
      27 * omega z a (3*D) + ∑ i, omega (y i) (s i) (R i) := by
  let f (i : I) := (Ioc 0 (R i)).indicator (density (y i) (s i))
  let z' j := (1/3:ℝ) • z j
  let a' j := (1/3:ℝ)*a j
  have hf (i) (_ : i ∈ Finset.univ) : Integrable (f i) volume :=
    (Network.Volume.integrable _ _ _ (hs i)).integrable_indicator measurableSet_Ioc
  have hg : Integrable ((Ioc 0 D).indicator (density z' a')) volume :=
    (Network.Volume.integrable _ _ _ (fun j =>
      mul_pos (show (0:ℝ) < 1/3 by norm_num) (ha j))).integrable_indicator measurableSet_Ioc
  have he : omega z a (3*D) = ∫ u, (Ioc 0 D).indicator (density z' a') u := by
    have ht := omega_scale z a (show (0:ℝ) < 1/3 by norm_num) (show 0 ≤ 3*D by positivity)
    rw [show (1/3:ℝ)*(3*D) = D by ring] at ht
    rw [integral_indicator measurableSet_Ioc]
    exact ht.symm
  have hi (i : I) : omega (y i) (s i) (R i) = ∫ u, f i u := by
    rw [omega,← integral_indicator measurableSet_Ioc]
  simp_rw [hi]
  rw [he,← integral_const_mul,← integral_finsetSum Finset.univ hf,
    ← integral_add (hg.const_mul _) (integrable_finsetSum Finset.univ hf),
    omega,← integral_indicator measurableSet_Ioc]
  refine integral_mono ((Network.Volume.integrable (labels y) (labels s) D
    (fun k => hs k.1 k.2)).integrable_indicator measurableSet_Ioc)
    ((hg.const_mul _).add (integrable_finsetSum Finset.univ hf)) fun u => ?_
  by_cases hu : u ∈ Ioc 0 D
  · rw [indicator_of_mem hu,indicator_of_mem hu]
    exact h.density_rooted s hu.1
  rw [indicator_of_notMem hu,indicator_of_notMem hu,mul_zero,zero_add]
  exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun x _ => density_nonneg _ _ x) u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius
end
