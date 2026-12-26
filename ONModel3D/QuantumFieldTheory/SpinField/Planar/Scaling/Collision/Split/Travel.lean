module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Translate

/-! The lattice version of endpoint/square.md (4). The common physical
radius fixes the number of layers left for the two reflected words.
A step costs at most a constant times the lattice spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open Critical Filter NonGaussian QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : State} {z : UnitFn} {Δ δ : ℝ} {a : Spacing} {k b : ℕ}

namespace Travel

private theorem swap (hν : IsFreeBoundaryState betaChi ν) (t : ℝ)
    (p : Site) (u v : Fin k → Site) :
    sites ν t (fun i => p + v i) (fun i => p + u i) = sites ν t u v := by
  have he : sites ν t u v = sites ν t v u := by rw [sites,sites,siteMoment_symm hν]
  have hs : Sum.elim (fun i => p + v i) (fun i => p + u i) =
      fun i => p + Sum.elim v u i := by
    funext i
    cases i <;> rfl
  rw [he,sites_eq_kernel,sites_eq_kernel,hs,Harmonic.kernel,Harmonic.kernel,
    Bridge.Chain.Lattice.value_shift hν]

private theorem sample_dist (a : Spacing) (u v : Site) :
    dist (latticePoint a.val u) (latticePoint a.val v) = a.val * dist u v := by
  have he : latticePoint a.val u - latticePoint a.val v = latticePoint a.val (u-v) := by
    funext i
    simp [latticePoint,mul_sub]
  rw [dist_eq_norm,he,norm_sample_site,dist_eq_norm]

private theorem near (ha : a.val ≤ δ) (hb : δ ≤ a.val * (b:ℝ)) {u : Site} {x : Point 2}
    (hu : dist (latticePoint a.val u) x ≤ δ) : dist u (cell a x) ≤ 2 * (b:ℝ) := by
  have he := dist_triangle (latticePoint a.val u) x (rounded a x)
  rw [dist_comm x,rounded,sample_dist] at he
  apply le_of_mul_le_mul_left _ a.property
  have hx := rounded_dist a x
  unfold rounded at hx
  linarith only [he,hu,hx,ha,hb]

private theorem gap (ha : a.val ≤ δ) (hb : a.val * (b:ℝ) ≤ 2 * δ) {x y : Point 2}
    (hd : 66 * δ ≤ dist x y) : 32 * (b:ℝ) ≤ dist (cell a x) (cell a y) := by
  have ht := dist_triangle4 x (rounded a x) (rounded a y) y
  rw [dist_comm x (rounded a x)] at ht
  have hh : 32 * (a.val * (b:ℝ)) ≤ dist (rounded a x) (rounded a y) := by
    linarith only [ht,hd,ha,hb,rounded_dist a x,rounded_dist a y]
  rw [rounded,rounded,sample_dist,mul_left_comm] at hh
  exact le_of_mul_le_mul_left hh a.property

private theorem cost {W : Site} {D : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ)
    (hb : δ ≤ a.val * (b:ℝ)) :
    5 * ‖W‖ * (2 * (D / ((b:ℝ)+1))) ≤ 10 * D / δ * ‖latticePoint a.val W‖ := by
  rw [norm_sample_site,← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (by positivity) hδ]
  have hl : δ ≤ a.val * ((b:ℝ)+1) :=
    hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) a.property.le)
  exact (mul_le_mul_of_nonneg_left hl (show 0 ≤ 5 * ‖W‖ * (2*D) by positivity)).trans_eq
    (by ring)

end Travel

open Travel

theorem travel (h : Regular ν z Δ) : Travel ν z := by
  intro k x y hxy
  let δ := dist x y / 66
  have hδ : 0 < δ := div_pos (dist_pos.mpr hxy) (by norm_num)
  obtain ⟨C,hC,he⟩ := h.lattice_bound (p := 2) (by linarith only [h.upper])
  let M := C * (1 + δ ^ (-(2:ℝ)))
  have hM : 0 < M := by unfold M; positivity
  let D := (k.factorial:ℝ) * M^k
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hM _)
  refine ⟨δ,10 * D / δ,hδ,by positivity,?_⟩
  filter_upwards [he,eventually_le_atBot (⟨δ,hδ⟩ : Spacing)] with a hC' ha
  change a.val ≤ δ at ha
  let b := ⌈δ / a.val⌉₊
  have hb : δ ≤ a.val * (b:ℝ) := (div_le_iff₀' a.property).mp (Nat.le_ceil _)
  have hb' : a.val * (b:ℝ) ≤ 2 * δ := by
    have ht : (b:ℝ) < δ / a.val + 1 := Nat.ceil_lt_add_one (div_pos hδ a.property).le
    rw [← sub_lt_iff_lt_add,lt_div_iff₀' a.property] at ht
    linarith only [ha,ht]
  have hsub (w : Site) (hw : (b:ℝ) ≤ ‖w‖) : (z a).val ^ 2 * twoPoint ν w ≤ M := by
    refine (hC' w).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_le_rpow_of_nonpos hδ ?_ (by norm_num))) hC.le)
    exact hb.trans (mul_le_mul_of_nonneg_left (hw.trans (le_add_of_nonneg_right zero_le_one))
      a.property.le)
  intro u v hu hv w hw
  rw [norm_sample_site] at hw
  refine (along_path (F := sites ν (z a).val) (by positivity : 0 ≤ 2 * (D / ((b:ℝ)+1)))
    (Travel.swap h.free _) (fun n d _ _ => step h.free (z a).property.le hM.le hsub n d)
    (gap ha hb' (x := x) (y := y) (by unfold δ; linarith))
    (fun i => near ha hb (hu i)) (fun i => near ha hb (hv i))
    (le_of_mul_le_mul_left (hw.trans hb) a.property)).trans (cost hD.le hδ hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
