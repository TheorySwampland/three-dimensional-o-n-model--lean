module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Decay.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Remote
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Far
import Mathlib.Tactic.NormNum

/-! Thermal information from a bounded sampled window to the entire
exterior of a growing disk, on the same pose and mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Decay

open Filter Metric Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Loop.Time
open Lower.Surface (test_ball_mem)
open scoped Topology Classical

theorem remote_cost_of_pose {b : ℕ → Length.Band} {t : ℕ → ℝ}
    {U : Filter ℕ} {ω : ℕ → Circle × ℂ} {A : Set ℂ} {ε : ℝ}
    (hz : Tendsto (fun i => exp (t i) * Thermal.m (b i)) U (𝓝 0))
    (ht : Tendsto t U atTop)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) (hA : Window A) (L : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, L < R ∧
      ∀ᶠ p in Light.mesh U,
        Patch.cost b (Lower.Contact.test t ω A)
          (Light.Recover.outside (Lower.Contact.test t ω (ball (0 : ℂ) R))) p ≤ ε := by
  let P := Lower.Contact.test t ω A
  obtain ⟨c,hb⟩ := Lower.Contact.size t ω hA
  let r := max L (max c 0) + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos ((le_max_right c 0).trans (le_max_right ..)) one_pos
  have hl : L < r := (le_max_left L _).trans_lt (lt_add_one _)
  have hbr : c ≤ r := (le_max_left c 0).trans ((le_max_right L _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨R,hR,hrecord⟩ := far_record hz ht hω hr (half_pos hε) (fun i => P i 0)
    (fun i x hx => (hb i x hx).trans (mul_le_mul_of_nonneg_left hbr (exp_pos _).le))
  let D := Light.Recover.outside (Lower.Contact.test t ω (ball (0 : ℂ) R))
  refine ⟨R,hl.trans hR,Light.eventually_mesh.mpr ?_⟩
  filter_upwards [hrecord] with i hi
  filter_upwards [hi] with n hn
  have hD : D i n ⊆ Equator.Plane.layer n := Finset.sdiff_subset
  have hfar (x) (hx : x ∈ D i n) : exp (t i)*R ≤ ‖position (ω i) x‖ :=
    le_of_not_gt fun hx' => (Finset.mem_sdiff.mp hx).2 ((test_ball_mem t ω R i n x).mpr hx')
  obtain ⟨hd,hinfo⟩ := hn.2 (D i n) hD hfar
  exact (Patch.limit b (A := P) (C := D) i n hd hn.1 hD).eventually_le_const
    (hinfo.trans_lt (half_lt_self hε))

theorem remote_cost {b : ℕ → Length.Band} {t : ℕ → ℝ}
    {U : Filter ℕ} {V : Ultrafilter Light.Index} {A : Set ℂ} {ε : ℝ}
    (hz : Tendsto (fun i => exp (t i) * Thermal.m (b i)) U (𝓝 0))
    (hV : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (hA : Window A) (L : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, L < R ∧
      ∀ᶠ p in V,
        Patch.cost b (Lower.Contact.test t (fun _ => (1,0)) A)
          (Light.Recover.outside (Lower.Contact.test t (fun _ => (1,0)) (ball (0 : ℂ) R))) p ≤ ε := by
  obtain ⟨R,hR,h⟩ := remote_cost_of_pose (ω := fun _ => (1,0)) hz ht
    (fun _ => (mem_cell 0).mpr (by norm_num)) hA L hε
  exact ⟨R,hR,h.filter_mono hV⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Decay
end
