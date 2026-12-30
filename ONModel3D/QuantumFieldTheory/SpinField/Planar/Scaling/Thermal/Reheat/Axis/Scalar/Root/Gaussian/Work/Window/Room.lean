module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Compact

/-! The moving magnetic windows and active stress points remain uniformly separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open QFTInfra.Foundation
open Stress (position)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity)
open Selection.Network.Eliminate.Origin.Cap.Traction (Room Steady roots side current blur profile_far blur_far)
open Response.Probe (profile)
open Collision (rounded rounded_dist)
open Read (Apart)

variable {m : ℕ} {f : Fin m → RealTest} {v : Fin m → Point 2} {P : Potential}
    {r D h : ℝ} {a : Spacing} {y : Config 2 m} {x : Point 2}

/-- Only a point where some derivative is nonzero can contribute to the work. -/
def Active (P : Potential) (x : Point 2) : Prop :=
  ∃ i j, fderiv ℝ (velocity P j) x (Pi.single i 1) ≠ 0

theorem inactive {w : Point 2}
    (h : Response.Flux.field (velocity P) =ᶠ[𝓝 x] fun _ => w) : ¬Active P x := by
  rintro ⟨i,j,hij⟩
  have he : ⇑(velocity P j) =ᶠ[𝓝 x] fun _ => w j := h.mono fun y hy => congrFun hy j
  exact hij (by rw [he.fderiv_eq,fderiv_const_apply,zero_apply])

theorem active_bound (hr : Room f v P r D) (hx : Active P x) : ‖x‖ ≤ D :=
  le_of_not_gt fun h => inactive (hr.vanish h) hx

theorem active_far (hr : Room f v P r D) (hx : Active P x)
    {i : Fin m} {p : Point 2} (hp : p ∈ tsupport ⇑(f i)) : 2*r < ‖x-p‖ :=
  lt_of_not_ge fun h => inactive (hr.flat i p hp x h) hx

theorem inactive_outside (hr : Room f v P r D) {n : ℕ} (hn : 0 < n)
    {a : Site} (ha : a ∉ roots f r D n) : ¬Active P (position (mesh n) a) := by
  obtain ⟨w,hw⟩ := hr.outside hn (s := 0) (by linarith only [hr.radius]) (by norm_num) ha
  exact inactive (hw _ (by simp))

/-- At an active point all components on this compact set are evaluated off the diagonals. -/
def domain (m : ℕ) (r D : ℝ) :=
  {y : Config 2 m | ‖y‖ ≤ 2*D + 1 ∧ Apart (2 * min 1 (r/16)) y}

theorem compact_domain (m : ℕ) (r D : ℝ) : IsCompact (domain m r D) := by
  refine (isCompact_closedBall (0 : Config 2 m) (2*D + 1)).of_isClosed_subset ?_ ?_
  · simp only [domain,Read.Apart,Set.ofPred_and]
    refine IsClosed.inter (isClosed_le continuous_norm continuous_const) (IsClosed.inter ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i).norm
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply i).sub (continuous_apply j)).norm
  exact fun z hz => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.1)

def windows (a : Spacing) (h : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    Fin m → RealTest := fun i => blur a (f i) (hf i) (Response.Probe.profile a h)

theorem close_windows (hf : ∀ i, HasCompactSupport ⇑(f i)) (hh : 0 < h)
    (hy : Integral.tests a (windows a h hf) y ≠ 0) (i : Fin m) :
    ∃ p ∈ tsupport ⇑(f i), ‖rounded a (y i) - p‖ ≤ 7*h + a.val := by
  by_contra! hfar
  exact hy (Finset.prod_eq_zero (Finset.mem_univ i)
    (blur_far (hf i) (fun _ hz => image_eq_zero_of_notMem_tsupport
      (profile_far (b := a) hh.le hz)) hfar))

theorem windows_bound (hr : Room f v P r D) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hh : 0 < h) (hu : 7*h + a.val ≤ 1)
    (hy : Integral.tests a (windows a h hf) y ≠ 0) (i : Fin m) :
    ‖rounded a (y i)‖ ≤ D + 1 := by
  obtain ⟨p,hp,he⟩ := close_windows hf hh hy i
  rw [add_comm D]
  exact (norm_le_norm_sub_add _ p).trans (add_le_add (he.trans hu) (hr.marks i p hp))

theorem windows_domain (hr : Room f v P r D) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hh : 0 < h) (hu : 7*h + a.val ≤ 1) (hs : 7*h + a.val ≤ r/4)
    (hy : Integral.tests a (windows a h hf) y ≠ 0) (hx : Active P x) :
    relative (rounded a ∘ y) x ∈ domain m r D := by
  have hD := hr.size
  have hρ := min_le_right 1 (r/16)
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_,fun i => ?_,?_⟩
  · exact (norm_sub_le (rounded a (y i)) x).trans ((add_le_add (windows_bound hr hf hh hu hy i)
      (active_bound hr hx)).trans_eq (by ring))
  · obtain ⟨p,hp,he⟩ := close_windows hf hh hy i
    change _ ≤ ‖rounded a (y i) - x‖
    rw [norm_sub_rev]
    linarith only [active_far hr hx hp,norm_sub_le_norm_sub_add_norm_sub x (rounded a (y i)) p,
      he,hs,hρ,hr.radius]
  intro i j hij
  obtain ⟨p,hp,he⟩ := close_windows hf hh hy i
  obtain ⟨q,hq,hg⟩ := close_windows hf hh hy j
  change _ ≤ ‖rounded a (y i) - x - (rounded a (y j) - x)‖
  rw [sub_sub_sub_cancel_right]
  rw [norm_sub_rev] at he
  linarith only [hr.apart i j hij p hp q hq,he,hg,hρ,hs,
    norm_sub_le_norm_sub_add_norm_sub p (rounded a (y i)) q,
    norm_sub_le_norm_sub_add_norm_sub (rounded a (y i)) (rounded a (y j)) q]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
