module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Above a local cell scale, charge the volume of balls
to the occupied cells, not to the number of individual legs
or the diameter of the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}

open Network.Volume (omega density balls center dist_center unitVolume ball_volume)
open Set Metric
open scoped ENNReal

variable {ι : Type} {z : ι → Point 2} {a : ι → ℝ} {D D' : ℝ}

theorem density_cover (h : ∀ i, ∃ x ∈ X, QFTInfra.Foundation.radius (z i - r • embed x) ≤ D)
    (a : ι → ℝ) {t : ℝ} (ht : 0 < t) (hd : D ≤ t) :
    density z a t ≤ X.card * (8*unitVolume)*t⁻¹ := by
  let f (x : ↥X) := ball (Volume.center (r • embed x.val)) (2*t)
  have hs : balls z a t ⊆ ⋃ x, f x := by
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_iUnion.mp hy
    obtain ⟨x,hx,he⟩ := h i
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    have hu := dist_triangle y (Volume.center (z i)) (Volume.center (r • embed x))
    rw [dist_center] at hu
    change dist y (Volume.center (z i)) < t at hi
    change dist y (Volume.center (r • embed x)) < 2*t
    linarith only [hi,hu,he,hd]
  have hf : volume (⋃ x, f x) < ⊤ := by
    refine (measure_iUnion_le _).trans_lt ?_
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top
  have hu := (measureReal_mono hs hf.ne).trans (measureReal_iUnion_fintype_le f)
  simp only [f,ball_volume _ (show 0 < 2*t by positivity),Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul] at hu
  refine (div_le_div_of_nonneg_right hu (show 0 ≤ t^4 by positivity)).trans_eq ?_
  field_simp
  ring

theorem omega_cover [Fintype ι] (hz : ∀ i, 0 < a i)
    (h : ∀ i, ∃ x ∈ X, QFTInfra.Foundation.radius (z i - r • embed x) ≤ D)
    (hD : 0 < D) (h' : D ≤ D') :
    omega z a D' ≤ omega z a D + X.card * (8*unitVolume)*Real.log (D'/D) := by
  have hi := Volume.integrable z a D' hz
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Icc D D') :=
    continuousOn_id.inv₀ fun _ hu => (hD.trans_le hu.1).ne'
  have hi' := (hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  unfold omega
  rw [← Ioc_union_Ioc_eq_Ioc hD.le h',setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc_right h')) (hi.mono_set (Ioc_subset_Ioc_left hD.le))]
  refine add_le_add le_rfl ?_
  have he : ∫ t in Ioc D D', t⁻¹ = Real.log (D'/D) := by
    rw [← intervalIntegral.integral_of_le h',integral_inv_of_pos hD (hD.trans_le h')]
  rw [← he,← integral_const_mul]
  exact setIntegral_mono_on (hi.mono_set (Ioc_subset_Ioc_left hD.le)) (hi'.const_mul _)
    measurableSet_Ioc fun _ hu => density_cover h a (hD.trans hu.1) hu.1.le


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
