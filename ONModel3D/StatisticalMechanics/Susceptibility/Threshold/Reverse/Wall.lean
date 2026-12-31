module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Local
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Update
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Ball

/-! Compare a cube-wall prediction with the projection outside a smaller
Euclidean ball. Transfer its smallness using the free cube of radius 4n
before enlarging that reference to any cube of radius at least 4n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse

open Filter MeasureTheory Direction
open QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Detect (Row freeCube)
open Heated.Rigid.Truncate (high)
open Synchronous (Reading)
open Determinant (predict)
open scoped Topology ENNReal

variable {β : ℝ} {ν : Law}

theorem wall_le (hg : IsGibbsState β ν) {r n : ℕ} (hr : 0 < r) (hn : r ≤ n)
    (X : Reading) :
    moment ν 2 (predict β (box (n-1)) X) ≤ Projection.D ν X r := by
  have hb : Bond.ball (r:ℝ) ⊆ box (n-1) :=
    (Exclusion.Wall.Response.ball_inside hr).trans
      (Critical.Cut.box_subset (Nat.sub_le_sub_right hn 1))
  have hp := Submodule.norm_starProjection_apply_le
    (Projection.outside ν (box (n-1))) (Projection.P ν r (Projection.vec ν X))
  rw [Projection.P_vec hg,Projection.project_vec hg,Projection.predict_tower β hb,
    Lp.norm_def,eLpNorm_congr_ae (Projection.vec_ae ν _)] at hp
  change _ ≤ ‖Projection.vec ν (predict β (Bond.ball r) X)‖ at hp
  rw [Projection.D,Projection.P_vec hg]
  exact hp

variable {ι : Type*} {l : Filter ι} {k P : ℕ}
    {n R : ι → ℕ} {X : ι → Reading} {w : ι → ℝ}

theorem wall (hν : Row β ν) (hn : Tendsto n l atTop) (hR : ∀ᶠ i in l, n i ≤ R i)
    (hX : ∀ᶠ i in l, DependsOn (X i) (box (n i) : Set Site))
    (hw : ∀ᶠ i in l, 0 < w i) (hk : 2 ≤ k) (hP : k*2 ≤ P)
    (hb : ∃ B : ℝ, ∀ᶠ i in l, high β P (X i) (n i) ≤ B * w i)
    (ht : Tendsto (fun i => moment ν 2 (predict β (box (n i-1)) (X i)) / w i) l (𝓝 0)) :
    Tendsto (fun i => moment (freeCube β (R i)) ((k+1:ℕ) : ℝ≥0∞)
      (predict β (box (n i-1)) (X i)) / w i) l (𝓝 0) := by
  let Y (i : ι) := predict β (box (n i-1)) (X i)
  have hY : ∀ᶠ i in l, DependsOn (Y i) (box (n i) : Set Site) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),hX] with i hi hx
    exact (Detect.wall_dependsOn (β := β) hi (X i).continuous.measurable hx).mono
      (Finset.coe_subset.mpr Finset.sdiff_subset)
  obtain ⟨B,hB⟩ := hb
  have hB' : ∀ᶠ i in l, moment (freeCube β (n i)) P (Y i) ≤ B * w i := by
    filter_upwards [hB] with i hi
    rwa [high_eq _ _ _ (by omega : 0 < P)] at hi
  have hz := normalized hν hn hY hw hk hP ⟨B,hB'⟩ ht
  obtain ⟨a,C,_,hc⟩ := Moment.compare
  have hz' := hz.const_mul C
  rw [mul_zero] at hz'
  refine squeeze_zero' ?_ ?_ hz'
  · exact hw.mono fun _ h => div_nonneg ENNReal.toReal_nonneg h.le
  filter_upwards [hn.eventually (eventually_ge_atTop a),hw,hY,hR] with i hi hwi hy hr
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hc hν).cube hi (Nat.succ_pos k) hy hr) hwi.le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse
end
