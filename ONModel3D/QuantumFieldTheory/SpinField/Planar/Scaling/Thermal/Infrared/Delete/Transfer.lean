module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete.Loss
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! The two cuts in the first-moment comparison of Ir8 (5). The remote
comparison acts only on bounded continuous readings of the true wall.
All other steps hold at a single, arbitrary nonnegative temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete

open Critical Collision Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction (cubeWall)
open scoped Topology

variable {β A C D d z a B : ℝ} {t s n L : ℕ} {X : Observable}

theorem predict_wall (β : ℝ) (ht : 0 < t) (hs : t ≤ s)
    (hx : DependsOn X (box (t-1) : Set Site)) :
    DependsOn (predict β s X) (cubeWall s : Set Site) :=
  wall β (ht.trans_le hs)
    (hx.mono (Finset.coe_subset.mpr (Cut.box_subset (Nat.sub_le_sub_right hs 1))))

theorem first_finite (hβ : 0 ≤ β) (hC : 0 < C) (hA : 0 < A) (hD : 0 ≤ D)
    (hp : Pinning β t C) (ha : Collar β t L A)
    (ht : 0 < t) (hs : 8*t < s) (hL : s ≤ L) (hn : 4*L ≤ n)
    (hx : DependsOn X (box (t-1) : Set Site))
    (hc : Loss s (punctured β t (4*L)) (punctured β t n) D d) :
    freePrediction β L X ≤
      D * A * (∫ σ, |predict β s X σ| ∂(XY.freeLaw β (box n)).toMeasure) +
        C * C * freePrediction β t X * d := by
  let F : Observable := |predict β s X|
  let f := density β t s (4*L)
  have h : 4*t+1 < s := by omega
  have hf := density_wall β h (4*L)
  have hF : DependsOn F (cubeWall s : Set Site) :=
    fun _ _ he => congrArg abs (predict_wall β ht (by omega : t ≤ s) hx he)
  have hX : DependsOn (f * F : Observable) (cubeWall s : Set Site) :=
    fun _ _ he => congrArg₂ (· * ·) (hf he) (hF he)
  have hb := mul_nonneg (mul_self_nonneg C) (freePrediction_nonneg β t X)
  have hu := hc.compare (X := f * F) hD hb hX (fun σ => mul_nonneg (density_pos ..).le (abs_nonneg _)) (by
    intro Y hy hy'
    have hg : DependsOn (F * Y : Observable) (cubeWall s : Set Site) :=
      fun _ _ he => congrArg₂ (· * ·) (hF he) (hy he)
    have he := density_normalized β h (by omega : s ≤ 4*L) (X := F * Y) hg
    simp only [ContinuousMap.mul_apply] at he ⊢
    simp_rw [mul_assoc (f _) (F _) (Y _)]
    exact he.trans_le (cap hβ hC hp ht hs (by omega : s ≤ 4*L) hx hy hy'))
  have hu' := density_normalized β h (by omega : s ≤ 4*L) hF
  have hv := density_factor β h (by omega : s ≤ n) (4*L) hF
  simp only [ContinuousMap.mul_apply, f] at hu
  rw [hu', hv] at hu
  refine (freePrediction_le_inner β (by omega) hL X).trans (hu.trans ?_)
  refine add_le_add ?_ le_rfl
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (density_bound hβ hA ha h hL hn) hD)
    (integral_nonneg fun _ => abs_nonneg _)

theorem first (hβ : 0 ≤ β) (hC : 0 < C) (hA : 0 < A) (hD : 0 ≤ D)
    (hp : Pinning β t C) (ha : Collar β t L A)
    (ht : 0 < t) (hs : 8*t < s) (hL : s ≤ L)
    (hx : DependsOn X (box (t-1) : Set Site))
    (hc : ∀ᶠ n in atTop, Loss s (punctured β t (4*L)) (punctured β t n) D d) :
    freePrediction β L X ≤ D*A * fullPrediction β s X + C*C * freePrediction β t X * d := by
  have hu := ((ProbabilityMeasure.continuous_integral_continuousMap
    |predict β s X|).tendsto _).comp (XY.tendsto_freeLaw hβ eventually_subset_box)
  apply ge_of_tendsto ((hu.const_mul (D*A)).add_const (C*C * freePrediction β t X * d))
  filter_upwards [hc, eventually_ge_atTop (4*L)] with n he hn
  exact first_finite hβ hC hA hD hp ha ht hs hL hn hx he

theorem high_finite (hβ : 0 ≤ β) (hC : 0 < C) (hz : 0 ≤ z)
    (hp : Pinning β t C) (ht : 0 < t) (hs : 8*t < s) (hn : s ≤ n)
    (hx : DependsOn X (box (t-1) : Set Site))
    (hc : Loss s (punctured β t n) (XY.freeLaw β (box n)) D d)
    (hB : C*C * (z * freePrediction β t X) * D ≤ B)
    (ha : C*C * (z * freePrediction β t X) * d ≤ a) :
    (∫ σ, max 0 (|z * predict β s X σ| - B) ∂(XY.freeLaw β (box n)).toMeasure) ≤ a := by
  have hf : DependsOn (|z • predict β s X| : Observable) (cubeWall s : Set Site) :=
    fun _ _ he => congrArg (fun x => |z*x|) (predict_wall β ht (by omega : t ≤ s) hx he)
  refine excess_le (X := |z • predict β s X|) (B := B) (ν := XY.freeLaw β (box n)) hf ?_
  intro Y hy hy₀ hy₁
  have hu := hc 1 zero_le_one Y hy hy₀ hy₁
  rw [one_mul] at hu
  have hv := mul_le_mul_of_nonneg_left (cap hβ hC hp ht hs hn hx hy hy₀) hz
  change (∫ σ, |z * predict β s X σ| * Y σ ∂(XY.freeLaw β (box n)).toMeasure) ≤ _
  simp only [abs_mul, abs_of_nonneg hz, mul_assoc z, integral_const_mul]
  refine hv.trans ?_
  rw [← mul_assoc, mul_left_comm z (C*C)]
  have hb := mul_nonneg (mul_self_nonneg C) (mul_nonneg hz (freePrediction_nonneg β t X))
  refine (mul_le_mul_of_nonneg_left hu hb).trans ?_
  rw [mul_add, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hB (integral_nonneg hy₀)) ha

theorem high (hβ : 0 ≤ β) (hC : 0 < C) (hz : 0 ≤ z)
    (hp : Pinning β t C) (ht : 0 < t) (hs : 8*t < s)
    (hx : DependsOn X (box (t-1) : Set Site))
    (hc : ∀ᶠ n in atTop, Loss s (punctured β t n) (XY.freeLaw β (box n)) D d)
    (hB : C*C * (z * freePrediction β t X) * D ≤ B)
    (ha : C*C * (z * freePrediction β t X) * d ≤ a) :
    (∫ σ, max 0 (|z * predict β s X σ| - B) ∂(XY.freeState β).toMeasure) ≤ a := by
  let F : Observable := ⟨fun σ => max 0 (|z * predict β s X σ| - B), continuous_const.max
    ((continuous_const.mul (predict β s X).continuous).abs.sub continuous_const)⟩
  have hu := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto _).comp
    (XY.tendsto_freeLaw hβ eventually_subset_box)
  apply le_of_tendsto hu
  filter_upwards [hc, eventually_ge_atTop s] with n he hn
  exact high_finite hβ hC hz hp ht hs hn hx he hB ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete
end
