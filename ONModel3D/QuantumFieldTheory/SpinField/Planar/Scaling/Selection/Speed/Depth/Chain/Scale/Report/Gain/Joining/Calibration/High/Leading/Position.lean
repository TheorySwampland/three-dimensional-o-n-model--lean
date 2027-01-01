module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Magnet

/-! Avoid the puncture by a common translation of the four words.
For a fixed exterior word, adjust its radius by a fixed number of
steps before taking the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Network Network.Flow Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Stress.Geometry (radius_pos radius_smul)
open Letter.Period.Magnetic.Short (lens)
open scoped Topology

def Within (w : Family) := ∀ i, (w.2 i).center ∈ Mobius.Inner 0 1
def Outside (w : Family) := ∀ i, (w.2 i).center ∈ Mobius.Outer 0 1

theorem inside (I : Family) : ∃ q : Sphere, ∀ i, Within (place q (column I i)) := by
  let z := Stress.Fusion.Odd.Magnet.center
  have hz : z ≠ 0 := Stress.Fusion.Odd.Magnet.center_nonzero
  have hr : QFTInfra.Foundation.radius z < 1 := Stress.Fusion.Odd.Magnet.center_inside
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ∀ j : Fin (column I i).1,
      z + t • ((column I i).2 j).center ∈ Mobius.Inner 0 1 := by
    simp only [Filter.eventually_all]
    intro i j
    have ht : Tendsto (fun t : ℝ => z + t • ((column I i).2 j).center) (𝓝 0) (𝓝 z) := by
      simpa only [id_eq,zero_smul,add_zero] using
        ((tendsto_id (x := 𝓝 (0:ℝ))).smul_const ((column I i).2 j).center).const_add z
    have hu := OrderedPhase.Flat.continuous_radius.continuousAt.tendsto.comp ht
    filter_upwards [ht.eventually (isOpen_ne.mem_nhds hz),hu.eventually (gt_mem_nhds hr)] with t hv hh
    exact ⟨hv,by rw [sub_zero]; exact hh⟩
  obtain ⟨t,ht,hp⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  refine ⟨(z,⟨t,hp⟩),fun i j => ?_⟩
  rw [place_center]
  exact ht i j

theorem outside (q : Sphere) {B : Spacing} (hb : 1 < B.val)
    {O : Family} (hO : Mark.Exterior O) :
    ∃ k, Outside (place (0,(remote q B k 0).2) O) := by
  have he : ∀ᶠ k in atTop, ∀ i : Fin O.1,
      1 < q.2.val * B.val^k * QFTInfra.Foundation.radius (O.2 i).center := by
    simp only [Filter.eventually_all]
    intro i
    have ht := ((tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop q.2.property).atTop_mul_const
      (radius_pos (hO.2.2 i))
    exact ht.eventually (eventually_gt_atTop _)
  obtain ⟨k,hk⟩ := he.exists
  refine ⟨k,fun i => ?_⟩
  unfold Mobius.Outer
  rw [place_center]
  change 1 < QFTInfra.Foundation.radius (0 + _ - 0)
  rw [zero_add,sub_zero,radius_smul (remote q B k 0).2.property.le]
  exact hk i

theorem remote_limit (q : Sphere) {B : Spacing} (hb : 1 < B.val) (k : ℕ) :
    Tendsto (fun n => (remote q B k n).1) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (B.val⁻¹)^n • q.1) atTop (𝓝 0)
  simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr B.property.le) (inv_lt_one_of_one_lt₀ hb)).smul_const q.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
