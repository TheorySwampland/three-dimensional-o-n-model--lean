module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Volume

/-! Use the half-open nearest-site cells to locate a point. The integral over any finite collection of these cells has a cost proportional to the number of sites and the current diagram size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
open Stress.Geometry (radius_smul)
open Network.Flow.Slot (scale scale_val scale_le_one)
open Letter.Period.Magnetic.Placement (place translate center_shift first_shift marks_shift)
variable {y : Point 2} {a : Spacing}

open Stress.Fixed.Construction.Mesh.Root (nearest phase phase_mem mem_cell measurable_nearest embed)
open Support (Fiber Carrier)
open Letter.Period.Magnetic (N)
variable {X Y : Finset Site} {r u U T : ℝ} {η θ : Wide}

def site (r : ℝ) (z : Space) := nearest (r⁻¹ • WithLp.ofLp z)

theorem site_measurable (r : ℝ) : Measurable (site r) :=
  measurable_nearest.comp ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.const_smul r⁻¹)

def region (r : ℝ) (X : Finset Site) : Set Space := (site r) ⁻¹' (X : Set Site)

theorem region_measurable (r : ℝ) (X : Finset Site) : MeasurableSet (region r X) :=
  site_measurable _ X.measurableSet

theorem site_near (hr : 0 < r) (z : Space) :
    ‖WithLp.ofLp z - r • embed (site r z)‖ ≤ r/2 := by
  let y := r⁻¹ • WithLp.ofLp z
  have hp : ‖Stress.Fixed.Construction.Mesh.Root.phase y‖ ≤ 1/2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun i => ?_
    obtain ⟨hl,hh⟩ := mem_cell.mp (phase_mem y) i
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith only [hl],hh.le⟩
  have he : WithLp.ofLp z - r • embed (site r z) = r • Stress.Fixed.Construction.Mesh.Root.phase y := by
    rw [Stress.Fixed.Construction.Mesh.Root.phase,smul_sub,show r • y = WithLp.ofLp z from smul_inv_smul₀ hr.ne' _]
    rfl
  rw [he,norm_smul_of_nonneg hr.le]
  exact (mul_le_mul_of_nonneg_left hp hr.le).trans_eq (by ring)

theorem region_cover (hr : 0 < r) (X : Finset Site) :
    region r X ⊆ ⋃ x : ↥X, ball (center (r • embed x.val)) (2*r) := by
  intro z hz
  refine mem_iUnion.mpr ⟨⟨site r z,hz⟩,?_⟩
  change dist (center (WithLp.ofLp z)) (center (r • embed (site r z))) < _
  rw [dist_center]
  linarith only [hr,site_near hr z,
    Current.Multiple.radius_le_norm (WithLp.ofLp z - r • embed (site r z))]

theorem region_finite (hr : 0 < r) (X : Finset Site) : volume (region r X) ≠ ⊤ := by
  refine ((measure_mono (region_cover hr X)).trans_lt ((measure_iUnion_le _).trans_lt ?_)).ne
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top

theorem region_volume (hr : 0 < r) (X : Finset Site) :
    volume.real (region r X) ≤ X.card * ((2*r)^3 * unitVolume) := by
  have hf : volume (⋃ x : ↥X, ball (center (r • embed x.val)) (2*r)) ≠ ⊤ := by
    refine ((measure_iUnion_le _).trans_lt ?_).ne
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top
  refine (measureReal_mono (region_cover hr X) hf).trans
    ((measureReal_iUnion_fintype_le _).trans_eq ?_)
  simp only [ball_volume _ (by positivity : 0 < 2*r),Finset.sum_const,
    Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
