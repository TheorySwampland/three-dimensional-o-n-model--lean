module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Region
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A dilation of joint operators controls the direct and inverted
support radii separately, even at arbitrarily small direct radius. -/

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

/-- A rescaled joint operator. Its two localization radii vary
in opposite directions. -/
def Annular (G : Ground H) (U : ℝ → Motion H) (V : Motion H)
    (l : Flow (Motion H)) (r b : ℝ) (A : H →L[ℂ] H) : Prop :=
  ∃ s R B, 0 < R ∧ exp s * R = r ∧ exp (-s) * R = b ∧
    Joint G U V l R B ∧ A = moved l B s

namespace Relations

omit [CompleteSpace H] in
theorem unscale (h : Relations U V l) (s t : ℝ) :
    U t * l s = l s * U (exp (-s)*t) := by
  rw [h.up,← mul_assoc (exp _),← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

set_option maxHeartbeats 600000 in
theorem scaled_moved (h : Relations U V l) (s t : ℝ) :
    moved U (moved l A s) t = moved l (moved U A (exp (-s)*t)) s := by
  change (U t * l s).conjStarAlgEquiv A = (l s * U (exp (-s)*t)).conjStarAlgEquiv A
  rw [h.unscale]

omit [CompleteSpace H] in
theorem scaled_transport (h : Relations U V l) (s : ℝ) (g : Parameter) :
    transport U V l g * l s =
      l s * transport U V l (exp (-s)*g.1,g.2.1,exp s*g.2.2) := by
  have hl (a : ℝ) : l a * l s = l s * l a := by rw [← l.add,add_comm,l.add]
  rw [transport,transport,mul_assoc,h.down_right,← mul_assoc,mul_assoc (U _),hl,
    ← mul_assoc,h.unscale]
  simp only [mul_assoc]

theorem scaled_chart (h : Relations U V l) (hA : ContDiffAt ℝ ∞ (sweep U V l A) 0)
    (s : ℝ) : ContDiffAt ℝ ∞ (sweep U V l (moved l A s)) 0 := by
  let f (g : Parameter) := (exp (-s)*g.1,g.2.1,exp s*g.2.2)
  have hf : ContDiffAt ℝ ∞ f 0 := by unfold f; fun_prop
  have h₀ : f 0 = 0 := by simp [f]
  rw [← h₀] at hA
  refine ((smooth_conjugation (l s)).contDiffAt.comp 0 (hA.comp 0 hf)).congr_of_eventuallyEq ?_
  refine .of_forall fun g => ?_
  change sweep U V l (moved l A s) g = (l s).conjStarAlgEquiv (sweep U V l A (f g))
  rw [sweep_eq,sweep_eq]
  change (transport U V l g * l s).conjStarAlgEquiv A =
    (l s * transport U V l (f g)).conjStarAlgEquiv A
  rw [h.scaled_transport]

end Relations

private theorem small_shift (s : ℝ) :
    Tendsto (fun t : ℝ => exp (-s)*t) (𝓝 0) (𝓝 0) := by
  simpa only [mul_zero] using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).const_mul (exp (-s))

private theorem scaled_smooth (h : Region G U V l) (hR : 0 < R)
    (hA : A ∈ smooth U (G.net.alg (near R))) (s : ℝ) :
    moved l A s ∈ smooth U (G.net.alg (near (exp s * R))) := by
  refine ⟨?_,?_⟩
  · rw [funext (h.toRelations.scaled_moved (A := A) s)]
    have hc : ContDiff ℝ ∞ (fun t => exp (-s)*t) := by fun_prop
    exact (smooth_conjugation (l s)).comp (hA.1.comp hc)
  filter_upwards [(small_shift s).eventually hA.2] with t ht
  rw [h.toRelations.scaled_moved,← h.scale s R hR,mem_conjugate,moved,
    StarAlgEquiv.symm_apply_apply]
  exact ht

namespace Annular

theorem direct (hA : Annular G U V l r b A) (h : Region G U V l) :
    A ∈ smooth U (G.net.alg (near r)) := by
  obtain ⟨s,R,B,hR,rfl,_,hB,rfl⟩ := hA
  exact scaled_smooth h hR hB.direct s

theorem inverse (hA : Annular G U V l r b A) (h : Region G U V l) :
    V.conjStarAlgEquiv A ∈ smooth U (G.net.alg (near b)) := by
  obtain ⟨s,R,B,hR,_,rfl,hB,rfl⟩ := hA
  change (V * l s).conjStarAlgEquiv B ∈ _
  rw [h.flip]
  exact scaled_smooth h hR hB.inverse (-s)

theorem chart (hA : Annular G U V l r b A) (h : Region G U V l) :
    ContDiffAt ℝ ∞ (sweep U V l A) 0 := by
  obtain ⟨s,R,B,_,_,_,hB,rfl⟩ := hA
  exact h.toRelations.scaled_chart hB.chart s

theorem move (hA : Annular G U V l r b A) (h : Region G U V l) :
    ∀ᶠ t in 𝓝 0, Annular G U V l (2*r) (2*b) (moved U A t) := by
  obtain ⟨s,R,B,hR,rfl,rfl,hB,rfl⟩ := hA
  have hm := h.small_time hR (show R < R+R/2 by linarith)
  filter_upwards [(small_shift s).eventually hm] with t ht
  refine ⟨s,2*R,_,by positivity,by ring,by ring,?_,h.toRelations.scaled_moved s t⟩
  exact h.joint (ht B (h.placed hB)) (by positivity) (by linarith)
    (h.toRelations.shifted hB.chart _)

end Annular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
