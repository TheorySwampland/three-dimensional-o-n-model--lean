module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Tolerance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Dual

/-! Replace the actual normalized point by its moving physical
test, uniformly over probes of unit free prediction. Both lattice
vectors are evaluated across the same cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame Space wave)
open Detection.Mixing (borel Advances Priced Tested Projection)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {N p q : ι → ℕ} {P : Fiber}
    {C D : Frame P l} {K : Family N Detection.Positive.Axial.width}
    {d a b y s t : ℝ} {x v : P.E} {ξ : ℝ → P.E}

variable {r : ι → ℕ} {ε : ℝ}

theorem PointField.replace (h : PointField C ξ d K)
    (ht : Current.BoundedTwist) (hn : Tendsto N l atTop) (ht' : 0 < t) (hy : t < y)
    (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t))
    (hr : ∀ᶠ i in l, 2 ≤ r i) (hs : ∀ᶠ i in l, 8*r i < p i) (he : 0 < ε) :
    ∀ᶠ z in (atTop : Filter ℕ).curry l, ∀ F, Allowed (r z.2) F →
      |evaluate (shifted N K d) d y z.1 z.2 F -
        ⟪borel (p z.2) F,C.lift z.2 (y^(2*d) • ξ (y-t))⟫_ℝ| ≤ ε := by
  obtain ⟨ha,hb⟩ := time_order hn hp (radius_limit hn (ht'.trans hy)) hy
  obtain ⟨A,hA,hA'⟩ := allowed_bound ht
  have hh := ((h _ (sub_pos.mpr hy) _ hb).const_mul A).const_mul |y^(2*d)|
  rw [mul_zero,mul_zero] at hh
  refine eventually_curry_iff.mpr ?_
  filter_upwards [eventually_curry_iff.mp (hh.eventually_le_const he)] with j hj
  have hu := Detection.Positive.size_large (Detection.Positive.Axial.width_pos j) hn
  filter_upwards [hr,hs,ha,hu.eventually_ge_atTop 1,hj] with i hi h₁ h₂ h₃ h₄ F hf
  have h₅ : ‖borel (p i) F‖ ≤ A := hA' _ _ hi h₁ F hf
  rw [evaluate,split_value (K := K) (p := p) (r := r) hf.1 hf.2.1 (by omega) h₂ h₃,
    map_smul,real_inner_smul_right,← mul_sub,abs_mul,← inner_sub_right]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right h₅ (norm_nonneg _))) (abs_nonneg _)) ?_
  rw [← dist_eq_norm]
  exact h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
