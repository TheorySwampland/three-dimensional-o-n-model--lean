module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! The exterior prediction bounds angular measurements of the
centered heat bond at the same magnetic normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Interaction hiding radius
open Stress.Geometry
open Stress.Insertion.Radial (inv_radius)
open Stress.Shear.Net.Quadrature (tile distance)
open Thermal.Infrared.Correlation (tick tick_unit)
open Thermal.Infrared.Moving
open Thermal.Infrared.Moving.Kelvin
open Wall.Read (clock gain Far innerWall response response_eq)
open Wall.Read.Word (ladder)
open Thermal.Bond (D D_pos ball width)
open Thermal.Bond.Single (vector)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Equator.Law (dimension)
open Angular.Lattice (Angle Probe mean)
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {n : ℕ} {d : ℝ} {p : Ultrafilter ℕ}

def price (ν : Thermal.Bond.State) (u : ℕ → ℕ) (d : ℝ) (r : ℕ × ℕ) :=
  (tick r.1)^d * (D ν (width 1 (u r.2)))⁻¹

def evaluate (ν : Thermal.Bond.State) (u : ℕ → ℕ) (d : ℝ) (r : ℕ × ℕ) :
    Angle →L[ℝ] ℝ :=
  pairer ν (observable (heatAngle ν (price ν u d r)))

theorem evaluate_eq (ν : Thermal.Bond.State) (u : ℕ → ℕ) (d : ℝ) (r : ℕ × ℕ) (Z : Angle) :
    evaluate ν u d r Z = (tick r.1)^d * response ν (u r.2) (observable Z) := by
  rw [evaluate,pairer_apply,heatAngle_observable,response_eq,Thermal.Infrared.pairing]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,price]

theorem excluded_tile (h : Realizes ν S f u Q) (j : ℕ) :
    ∀ᶠ i in atTop, ∀ y : Point 2, (1/2:ℝ) < ‖y‖ →
      tile (spacing h.pos (j,i)) y ∈ (ball (width ((clock j).val/8) (u i)) : Set Site)ᶜ := by
  have hl := spacing_zero h j
  change Tendsto (fun i => (spacing h.pos (j,i)).val) atTop (𝓝 0) at hl
  filter_upwards [hl.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with i hi
  intro y hy hn
  let a := spacing h.pos (j,i)
  let z := tile a y
  have hs : ‖z‖ ≤ ‖NonGaussian.Height.point z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg (NonGaussian.Height.point z))).mpr fun k => by
      rw [Int.norm_eq_abs]
      exact NonGaussian.Height.Wave.abs_coord_le (NonGaussian.Height.point z) k
  have hz := Thermal.Bond.mem_ball.mp hn
  have hsmall : a.val * width ((clock j).val/8) (u i) = 1/8 := by
    change (((u i : ℝ)⁻¹) / (beat (j+2)).val) * (((clock j).val/8) * (u i : ℝ) / 4) = 1/8
    rw [interval j]
    have hni : (u i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h.pos i).ne'
    field_simp [(clock j).property.ne',hni]
  have hnorm : ‖Stress.position a z‖ = a.val * ‖z‖ := norm_sample_site a z
  have hclose := distance a y
  rw [show tile a y = z from rfl] at hclose
  have he := (mul_lt_mul_of_pos_left (hs.trans_lt hz) a.property).trans_eq hsmall
  have hy' := norm_le_norm_sub_add y (Stress.position a z)
  rw [norm_sub_rev,hnorm] at hy'
  change a.val < 1/4 at hi
  linarith only [hy,hi,hclose,he,hy']

theorem excluded_probe (h : Realizes ν S f u Q) (hh : 0 < gain Q) (j : ℕ)
    {U : Set (Point 2)} (hU : ∀ z ∈ U, z ≠ 0 ∧ radius z < 1) :
    ∀ᶠ i in atTop, ∀ z ∈ U,
      (probe (dimension f Q) Planar.Recovery.Layer.Match.Sphere.unit (spacing h.pos (j,i)) (amplitude ν S f Q hh h.pos (j,i))).site z ∈
        (ball (width ((clock j).val/8) (u i)) : Set Site)ᶜ := by
  filter_upwards [excluded_tile h j] with i hi z hz
  rw [site,show Planar.Recovery.Layer.Match.Sphere.unit.val = 1 from rfl,one_smul]
  apply hi
  have ht : 1 < radius (inversion z) := by
    rw [inv_radius (hU z hz).1]
    exact (one_lt_inv₀ (radius_pos (hU z hz).1)).mpr (hU z hz).2
  have hle := Collision.Ring.radius_le_two_norm (inversion z)
  rw [interaction_radius] at hle
  linarith only [ht,hle]

private theorem square_bound (hν : IsFreeBoundaryState betaChi ν) {L : ℝ} (r : ℕ × ℕ)
    (hb : (tick r.1)^d * ‖innerWall ν (clock r.1) (u r.2)‖ ≤ L) {Z : Angle}
    (hZ : Far (u r.2) (clock r.1) (observable Z)) :
    (evaluate ν u d r Z)^2 ≤ L^2 * mean ν (Z*Z) := by
  rw [evaluate_eq,hZ.pair hν]
  have hh : |(tick r.1)^d * ⟪innerWall ν (clock r.1) (u r.2),vector ν (observable Z)⟫_ℝ| ≤
      L * ‖vector ν (observable Z)‖ := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (tick_unit _).1.le _)]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..)
      (Real.rpow_nonneg (tick_unit _).1.le _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hv : ‖vector ν (observable Z)‖^2 = mean ν (Z*Z) := by
    rw [← real_inner_self_eq_norm_sq,vector,ContinuousMap.inner_toLp]
    simp only [mean,observable,ContinuousMap.comp_apply,ContinuousMap.mul_apply,
      starRingEnd_apply,star_trivial]
    rfl
  simpa only [sq_abs,mul_pow,hv] using pow_le_pow_left₀ (abs_nonneg _) hh 2

theorem cost_bound (hν : IsFreeBoundaryState betaChi ν) (hA : Thermal.Length.Return.Active ν)
    {U : Set (Point 2)} (hU : IsCompact U) {α C B L : ℝ}
    (hα : 0 < α) (hu : α < 3/2)
    {ξ : ℕ × ℕ → Probe} {b : ℕ × ℕ → Spacing}
    (hb : ∀ᶠ r in ladder p, Mean.Bound ν U α C B (b r) (ξ r))
    (hf : ∀ᶠ r in ladder p, ∀ y ∈ U,
      (ξ r).site y ∈ (ball (width ((clock r.1).val/8) (u r.2)) : Set Site)ᶜ)
    (hW : ∀ᶠ r in ladder p, (tick r.1)^d * ‖innerWall ν (clock r.1) (u r.2)‖ ≤ L)
    (q : Fin n → Bool) :
    ∃ M : ℝ, ∀ᶠ r in ladder p,
      MemLp (fun z => evaluate ν u d r ((ξ r).mode q z)) 2 (domain U n) ∧
      cost (domain U n) (fun z => evaluate ν u d r ((ξ r).mode q z)) ≤ M := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  obtain ⟨J,hJ,hprice⟩ := Mean.major_pair hU hα hu C B q
  refine ⟨L^2*J,?_⟩
  filter_upwards [hb,hf,hW] with r hr hr' hWall
  have ht := hr.mem hU q
  obtain ⟨hm,hM⟩ := hprice hr hA (Mean.compares_self hA (ξ r) U (n+n))
  refine ⟨(evaluate ν u d r).comp_memLp' ht,Response.schwarz hJ ((evaluate ν u d r).comp_memLp' ht) hm hM ?_⟩
  apply Thermal.Infrared.Moving.schwarz ht
  · exact (Thermal.Infrared.Moving.Quadrature.inside hU n).mono fun _ hz =>
      Mean.depends _ q fun k => hr' _ (hz k)
  · intro Z hZ
    exact square_bound hν r hWall hZ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical
end
