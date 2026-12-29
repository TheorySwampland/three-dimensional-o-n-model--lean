module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Interpolation

/-! A cubic magnetic state has every finite integral moment.
The finite energy cutoff is selected after the desired moment.
The estimates after placement use exactly the original field norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open Critical.Interaction (radius)
open NonGaussian (betaChi)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Stress.Insertion.Radial (Eigen Band UnitRadius flow band_mono)
local notation "G" => magneticExtension (normalizedKernel Q)

variable (h : Joint Q) {z : space Q Δ} {p : ℕ}

theorem scale_bound {F : Radial.interior Q 0 unit} {C : ℝ}
    (hC : ∀ᵐ ω ∂(normalizedLaw Q).toMeasure, |F.val ω| ≤ C)
    (n : ℕ) :
    ∀ᵐ ω ∂(normalizedLaw Q).toMeasure,
      |realize s h (flow G Δ (ratio n).val (Radial.inward s 0 unit F)) ω| ≤ C := by
  obtain ⟨P,hP,hp⟩ := shrink s (ratio n) (ratio_unit n).2 F
  rw [← hp,realize_projection]
  refine project_bound h.le (F := P.val) ?_
  rw [hP]
  let m := preserving s 0 (ratio n)
  filter_upwards [Lp.coeFn_compMeasurePreserving F.val m,
    m.quasiMeasurePreserving.ae hC] with ω he hω
  exact (congrArg abs he).trans_le hω

theorem realize_moment (hz : Eigen G Δ 3 z) (hp : 2 ≤ p) :
    MemLp (realize s h z) p (normalizedLaw Q).toMeasure := by
  have he : (3:ℝ) ≤ ((3+3*p:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right 3 (3*p)
  obtain ⟨F,hF,ho⟩ := prepare s h z (band_mono he hz.band)
  obtain ⟨B,hB⟩ := hF
  let y := Radial.inward s 0 unit F
  let C := max ‖y-z‖ B
  let Y := fun n : ℕ => ((2:ℝ)^3)^n • realize s h (flow G Δ (ratio n).val y)
  refine interpolation hp (Y := Y) (C := C) ((norm_nonneg _).trans (le_max_left ..)) ?_ ?_
  · intro n
    filter_upwards [Lp.coeFn_smul (((2:ℝ)^3)^n)
      (realize s h (flow G Δ (ratio n).val y)),scale_bound s h hB n] with ω hm hc
    unfold Y
    rw [hm,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < ((2:ℝ)^3)^n),
      mul_comm C]
    exact mul_le_mul_of_nonneg_left (hc.trans (le_max_right _ _)) (by positivity)
  intro n
  unfold Y
  rw [← map_smul,← map_sub,LinearIsometry.norm_map]
  exact (rate s hz ho n).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

theorem insertion_moment (hz : Eigen G Δ 3 z) (hp : 2 ≤ p)
    (x : Point 2) (r : Spacing) :
    MemLp (insertion s h z x r) p (normalizedLaw Q).toMeasure := by
  have ht : MemLp (chart s h x r z) p (normalizedLaw Q).toMeasure :=
    (memLp_congr_ae (Lp.coeFn_compMeasurePreserving _ (preserving s x r))).mpr
      ((realize_moment s h hz hp).comp_measurePreserving (preserving s x r))
  exact (memLp_congr_ae (Lp.coeFn_smul _ _)).mpr (ht.const_smul _)

theorem insertion_cost (z : space Q Δ) (p : ℕ) (x : Point 2) (r : Spacing) :
    lpNorm (insertion s h z x r) p (normalizedLaw Q).toMeasure =
      (r.val^3)⁻¹ * lpNorm (realize s h z) p (normalizedLaw Q).toMeasure := by
  rw [insertion,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul _ _),toReal_eLpNorm,
    lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg r.property.le 3))]
  congr 1
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact congrArg ENNReal.toReal ((eLpNorm_congr_ae
    (Lp.coeFn_compMeasurePreserving _ (preserving s x r))).trans
      (eLpNorm_comp_measurePreserving (Lp.memLp _).aestronglyMeasurable (preserving s x r)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
