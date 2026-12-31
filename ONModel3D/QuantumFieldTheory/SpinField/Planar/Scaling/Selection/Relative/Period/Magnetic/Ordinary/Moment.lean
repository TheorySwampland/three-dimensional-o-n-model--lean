module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Aperture

/-! Uniform integrability for radial insertions of dimensions between
zero and three. The same interpolation cutoff works throughout the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Critical MeasureTheory Filter Stress
open Letter.Packet.Field Letter.Packet.Field.Plane
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Eigen Band flow band_mono)
open Selection.Return.Local.Response (UniformMoment)
open Vertex (Joint realize chart ratio ratio_unit ratio_cancel prepare interpolation scale_bound preserving)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ)
    {z y : space Q Δ} {p : ℕ}

local notation "G" => magneticExtension (normalizedKernel Q)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

private theorem factor (hd : d ≤ 3) (n : ℕ) :
    ((ratio n).val^d)⁻¹ ≤ ((2:ℝ)^3)^n := by
  have h := Real.rpow_le_rpow_of_exponent_ge (ratio n).property (ratio_unit n).2 hd
  rw [Real.rpow_ofNat] at h
  rw [inv_eq_one_div,div_le_iff₀ (Real.rpow_pos_of_pos (ratio n).property d)]
  exact (ratio_cancel n).symm.trans_le (mul_le_mul_of_nonneg_left h (by positivity))

include s in
private theorem rate (hz : Eigen G Δ d z) (hd : d ≤ 3)
    (hy : y - z ∈ (Band G Δ ((3+3*p:ℕ):ℝ))ᗮ) (n : ℕ) :
    ‖z - ((ratio n).val^d)⁻¹ • flow G Δ (ratio n).val y‖ ≤
      ‖y-z‖ * ((1/2:ℝ)^(3*p))^n := by
  have hp := Real.rpow_pos_of_pos (ratio n).property d
  have hl := Multiple.Expansion.orthogonal_decay s.geometry.conformal s.geometry.bounded
    (Nat.cast_nonneg _) (ratio_unit n) hy
  rw [Real.rpow_natCast] at hl
  have he : ((ratio n).val^d)⁻¹ • flow G Δ (ratio n).val z = z := by
    rw [hz _ (ratio_unit n),inv_smul_smul₀ hp.ne']
  rw [norm_sub_rev]
  calc
    _ = ‖((ratio n).val^d)⁻¹ • flow G Δ (ratio n).val (y-z)‖ := by rw [map_sub,smul_sub,he]
    _ ≤ ((2:ℝ)^3)^n * ((ratio n).val^(3+3*p)*‖y-z‖) := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le)]
      exact mul_le_mul (factor hd n) hl (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← mul_assoc,pow_add,← mul_assoc,ratio_cancel,one_mul,mul_comm]
      change ‖y-z‖ * (((1/2:ℝ)^n)^(3*p)) = _
      rw [← pow_mul,← pow_mul,mul_comm n]

variable (h : Joint Q)

theorem realize_moment (hz : Eigen G Δ d z) (hd : d ≤ 3) (hp : 2 ≤ p) :
    MemLp (realize s h z) p μ := by
  have he : (3:ℝ) ≤ ((3+3*p:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right 3 (3*p)
  obtain ⟨F,hF,ho⟩ := prepare s h z (band_mono (hd.trans he) hz.band)
  obtain ⟨B,hB⟩ := hF
  let y := Radial.inward s 0 Vertex.unit F
  let C := max ‖y-z‖ B
  let Y := fun n : ℕ => ((ratio n).val^d)⁻¹ • realize s h (flow G Δ (ratio n).val y)
  refine interpolation hp (Y := Y) (C := C) ((norm_nonneg _).trans (le_max_left ..)) ?_ ?_
  · intro n
    filter_upwards [Lp.coeFn_smul (((ratio n).val^d)⁻¹)
      (realize s h (flow G Δ (ratio n).val y)),scale_bound s h hB n] with ω hm hc
    unfold Y
    rw [hm,Pi.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos (ratio n).property d)),mul_comm C]
    exact mul_le_mul (factor hd n) (hc.trans (le_max_right _ _)) (abs_nonneg _) (by positivity)
  intro n
  unfold Y
  rw [← map_smul,← map_sub,LinearIsometry.norm_map]
  exact (rate s hz hd ho n).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

def insertion (d : ℝ) (z : space Q Δ) (x : Point 2) (r : Spacing) :=
  (r.val^d)⁻¹ • chart s h x r z

theorem insertion_inside (d : ℝ) (z : space Q Δ) (x : Point 2) (r : Spacing) :
    insertion s h d z x r ∈ Radial.interior Q x r :=
  (Radial.interior Q x r).smul_mem _ (Vertex.chart_inside s x r h z)

theorem insertion_moment (hz : Eigen G Δ d z) (hd : d ≤ 3) (hp : 2 ≤ p)
    (x : Point 2) (r : Spacing) :
    MemLp (insertion s h d z x r) p μ := by
  have ht : MemLp (chart s h x r z) p μ :=
    (memLp_congr_ae (Lp.coeFn_compMeasurePreserving _ (preserving s x r))).mpr
      ((realize_moment s h hz hd hp).comp_measurePreserving (preserving s x r))
  exact (memLp_congr_ae (Lp.coeFn_smul _ _)).mpr (ht.const_smul _)

theorem insertion_cost (d : ℝ) (z : space Q Δ) (p : ℕ) (x : Point 2) (r : Spacing) :
    lpNorm (insertion s h d z x r) p μ = (r.val^d)⁻¹ * lpNorm (realize s h z) p μ := by
  rw [insertion,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul _ _),toReal_eLpNorm,
    lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg r.property.le _))]
  congr 1
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact congrArg ENNReal.toReal ((eLpNorm_congr_ae
    (Lp.coeFn_compMeasurePreserving _ (preserving s x r))).trans
      (eLpNorm_comp_measurePreserving (Lp.memLp _).aestronglyMeasurable (preserving s x r)))

theorem uniform_insertion (hz : Eigen G Δ d z) (hd : d ≤ 3) (hd₀ : 0 ≤ d)
    (x : ℕ → Point 2) {R : Spacing} {r : ℕ → Spacing}
    (hr : ∀ n, R.val ≤ (r n).val) :
    UniformMoment Q (fun n => ⇑(insertion s h d z (x n) (r n))) := by
  intro p hp
  refine ⟨(R.val^d)⁻¹ * lpNorm (realize s h z) p μ,
    fun n => ⟨insertion_moment s h hz hd hp _ _,?_⟩⟩
  rw [insertion_cost]
  exact mul_le_mul_of_nonneg_right (inv_anti₀
    (Real.rpow_pos_of_pos R.property d) (Real.rpow_le_rpow R.property.le (hr n) hd₀)) lpNorm_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
