module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement

/-! A strictly positive lower bound on the raw two-source pairing
suffices. Normalize only the distant source so that the near preparation
and its one-point expectation remain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement

open Filter MeasureTheory StatisticalMechanics
open Thermal.Ring (inner)
open Single (depth)
open Stress.Fixed (prediction)
open Wall (Geometry nearScale farScale vacuum)
open scoped Topology

variable {B K n t r : ℕ} {d M : ℝ}
open Stress.Fixed (prediction_smul)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
  {X Z : ι → Wall.Observable} {x : ι → Site} {a c : ℝ}

theorem Local.divide (h : Local l N c Z) {w : ι → ℝ} (ha : 0 < a)
    (hw : ∀ᶠ i in l, a ≤ w i) : Local l N c (fun i => (w i)⁻¹ • Z i) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨a⁻¹ * max M 0,?_⟩
  filter_upwards [hM,hw] with i hi he
  have hp := ha.trans_le he
  refine ⟨fun σ => mul_nonneg (inv_nonneg.mpr hp.le) (hi.1 σ),
    fun _ _ h => congrArg ((w i)⁻¹ * ·) (hi.2.1 h),?_⟩
  change prediction ((w i)⁻¹ • (⇑(Z i))) _ ≤ _
  rw [prediction_smul, abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_left (hi.2.2.trans (le_max_left _ _))
    (inv_pos.mpr hp).le).trans
    (mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le ha he)
      (le_max_right _ _))

def normalized (X Z : ι → Wall.Observable) (x : ι → Site) (i : ι) : Wall.Observable :=
  (pairing X Z x i)⁻¹ • Z i

theorem pairing_normalized {i : ι} (h : 0 < pairing X Z x i) :
    pairing X (normalized X Z x) x i = 1 := by
  change (∫ σ, X i σ * ((pairing X Z x i)⁻¹ * Z i (shift (x i) σ)) ∂vacuum) = 1
  simp_rw [mul_left_comm (X i _), integral_const_mul]
  exact inv_mul_cancel₀ h.ne'


theorem normalize [l.NeBot] (ht : Current.BoundedTwist) (hB : 8 < B) (hK : 256 ≤ K)
    (hu : Tendsto N l atTop) (hX : Local l N (scale B K) X) (hZ : Local l N 1 Z)
    (hx : ∀ᶠ i in l, 40 * (↑(4 * B * N i : ℕ) : ℝ) ≤ ‖x i‖)
    (ha : 0 < a) (hpair : ∀ᶠ i in l, a ≤ pairing X Z x i) (d : ℝ) :
    ∃ P : ι → Wall.Pair,
      (∀ᶠ i in l, (P i).X = X i ∧ ∀ σ, (P i).Y σ = normalized X Z x i (shift (x i) σ)) ∧
      (∀ᶠ i in l, Geometry (P i) B K (N i)) ∧
      (∃ C : ℝ, ∀ c > C, ∀ᶠ i in l, Cover (P i) B K (N i) d c) ∧
      Tendsto (fun i => ∫ σ, (P i).source σ ∂vacuum) l (𝓝 1) := by
  have hz : Local l N 1 (normalized X Z x) := hZ.divide ha hpair
  obtain ⟨P,hp,hg,hc,he⟩ := realize ht hB hK hu hX hz hx d
  refine ⟨P,hp,hg,hc,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [he,hpair] with i hi hb
  exact (hi.trans (pairing_normalized (ha.trans_le hb))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement
end
