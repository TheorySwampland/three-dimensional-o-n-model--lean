module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Annular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Annular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real time interval of locality for rescaled joint
operators is uniform at fixed inner and outer radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {x y : H} {s t a b : ℝ}

open Radial (Strong moved smooth near)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (conjugate mem_conjugate)
open Real (log exp)

variable [CompleteSpace H] {G : Ground H} {r R : ℝ} {A B : H →L[ℂ] H}

namespace Region

private theorem radius {s R r b : ℝ} (hR : 0 < R)
    (hr : exp s * R = r) (hb : exp (-s) * R = b) :
    R = Real.sqrt (r*b) ∧ s = log (r / Real.sqrt (r*b)) := by
  have he : r*b = R^2 := by
    rw [← hr,← hb,mul_mul_mul_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,sq]
  rw [he,Real.sqrt_sq hR.le,← hr,mul_div_cancel_right₀ _ hR.ne',Real.log_exp]
  exact ⟨rfl,rfl⟩

theorem small_annular (h : Region G U V l) (hr : 0 < r) (hb : 0 < b) :
    ∀ᶠ t in 𝓝 0, ∀ A, Annular G U V l r b A →
      Annular G U V l (2*r) (2*b) (moved U A t) := by
  let R := Real.sqrt (r*b)
  let s := log (r/R)
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hr hb)
  have hm := h.small_time hR (show R < R+R/2 by linarith)
  filter_upwards [(small_shift s).eventually hm] with t ht A hA
  obtain ⟨s',R',B,hR',ha,hb',hB,rfl⟩ := hA
  obtain ⟨he,hf⟩ := radius hR' ha hb'
  change R' = R at he
  change s' = s at hf
  subst R' s'
  refine ⟨s,2*R,_,by positivity,by rw [← ha]; ring,by rw [← hb']; ring,
    ?_,h.toRelations.scaled_moved s t⟩
  exact h.joint (ht B (h.placed hB)) (by positivity) (by linarith)
    (h.toRelations.shifted hB.chart _)

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
