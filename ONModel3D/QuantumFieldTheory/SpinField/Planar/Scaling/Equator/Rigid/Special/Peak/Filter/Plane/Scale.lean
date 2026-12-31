module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Approx
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous convergence on all three generators is stable under
a fixed change of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {x y : H} {s t a b : ℝ}

namespace Relations

theorem axis_derivatives (h : Relations U V l)
    (hx : DifferentiableAt ℝ (path U V l x) 0) :
    DifferentiableAt ℝ (fun t => U t x) 0 ∧ DifferentiableAt ℝ (fun t => l t x) 0 ∧
    DifferentiableAt ℝ (fun t => opposite U V t x) 0 := by
  have along (f : ℝ → Parameter) (W : ℝ → Motion H)
      (hf : DifferentiableAt ℝ f 0) (hf₀ : f 0 = 0)
      (he : ∀ t, transport U V l (f t) = W t) :
      DifferentiableAt ℝ (fun t => W t x) 0 := by
    rw [← hf₀] at hx
    exact (hx.comp 0 hf).congr_of_eventuallyEq (.of_forall fun t =>
      DFunLike.congr_fun (he t).symm x)
  exact ⟨along (fun t => (t,0,0)) U (by fun_prop) rfl h.axis_time,
    along (fun t => (0,t,0)) l (by fun_prop) rfl h.axis_scale,
    along (fun t => (0,0,t)) _ (by fun_prop) rfl h.axis_other⟩

theorem scaled_path (h : Relations U V l)
    (hx : ContDiffAt ℝ 1 (path U V l x) 0) (s : ℝ) :
    ContDiffAt ℝ 1 (path U V l (l s x)) 0 := by
  let f (g : Parameter) := (Real.exp (-s)*g.1,g.2.1,Real.exp s*g.2.2)
  have hf : ContDiffAt ℝ 1 f 0 := by unfold f; fun_prop
  have h₀ : f 0 = 0 := by simp [f]
  rw [← h₀] at hx
  refine ((l s).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.comp
    0 (hx.comp 0 hf) |>.congr_of_eventuallyEq ?_
  exact .of_forall fun g => DFunLike.congr_fun (h.scaled_transport s g) x

private theorem scaled_deriv {W : ℝ → Motion H} {c : ℝ}
    (hW : ∀ t : ℝ, W t * l s = l s * W (c*t))
    (hx : DifferentiableAt ℝ (fun t => W t x) 0) :
    deriv (fun t => W t (l s x)) 0 = l s (c • deriv (fun t => W t x) 0) := by
  have hf : HasDerivAt (fun t => c*t) c 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul c
  have he := ((l s).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) (hx.hasDerivAt.scomp_of_eq 0 hf (mul_zero _).symm)
  exact (he.congr_of_eventuallyEq (f₁ := fun t => W t (l s x))
    (.of_forall fun t => DFunLike.congr_fun (hW t) x)).deriv

theorem scaled_limit (h : Relations U V l) {z : ℕ → H}
    (hx : DifferentiableAt ℝ (path U V l x) 0)
    (hz : ∀ n, DifferentiableAt ℝ (path U V l (z n)) 0)
    (ht : Tendsto (fun n => graph U V l (z n)) atTop (𝓝 (graph U V l x))) (s : ℝ) :
    Tendsto (fun n => graph U V l (l s (z n))) atTop (𝓝 (graph U V l (l s x))) := by
  have step (W : ℝ → Motion H) (c : ℝ)
      (hW : ∀ t : ℝ, W t * l s = l s * W (c*t))
      (hd : ∀ y, DifferentiableAt ℝ (path U V l y) 0 → DifferentiableAt ℝ (fun t => W t y) 0)
      (hh : Tendsto (fun n => deriv (fun t => W t (z n)) 0) atTop (𝓝 (deriv (fun t => W t x) 0))) :
      Tendsto (fun n => deriv (fun t => W t (l s (z n))) 0) atTop
        (𝓝 (deriv (fun t => W t (l s x)) 0)) := by
    rw [scaled_deriv hW (hd x hx)]
    exact (((l s).continuous.tendsto _).comp (hh.const_smul c)).congr fun n =>
      (scaled_deriv hW (hd _ (hz n))).symm
  have hl (t : ℝ) : l t * l s = l s * l (1*t) := by rw [one_mul,← l.add,add_comm,l.add]
  exact (((l s).continuous.tendsto x).comp ht.fst_nhds).prodMk_nhds
    ((step U _ (h.unscale s) (fun _ hy => (h.axis_derivatives hy).1) ht.snd_nhds.fst_nhds).prodMk_nhds
      ((step l 1 hl (fun _ hy => (h.axis_derivatives hy).2.1) ht.snd_nhds.snd_nhds.fst_nhds).prodMk_nhds
        (step _ _ (fun t => h.down_right t s) (fun _ hy => (h.axis_derivatives hy).2.2)
          ht.snd_nhds.snd_nhds.snd_nhds)))

end Relations

open Radial (Strong moved smooth near)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (conjugate mem_conjugate)
open Real (log exp)

variable [CompleteSpace H] {G : Ground H} {r R : ℝ} {A B : H →L[ℂ] H}

/-- Local graph approximation with any prescribed direct radius. -/
theorem Annular.approx (h : Region G U V l) (hr : 0 < r)
    (hx : ContDiffAt ℝ 1 (path U V l x) 0) :
    ∃ A : ℕ → H →L[ℂ] H, (∀ n, Annular G U V l r (16/r) (A n)) ∧
      Tendsto (fun n => graph U V l (A n G.vacuum)) atTop (𝓝 (graph U V l x)) := by
  let s := log (r/4)
  let y := l (-s) x
  have hy : ContDiffAt ℝ 1 (path U V l y) 0 := h.toRelations.scaled_path hx (-s)
  have he : l s y = x := by
    change (l s * l (-s)) x = x
    rw [← l.add,add_neg_cancel,l.zero]
    rfl
  obtain ⟨B,hB,h₀,h₁,h₂,h₃⟩ := Joint.approx h (r := 4) le_rfl hy
  have hb : Tendsto (fun n => graph U V l (B n G.vacuum)) atTop (𝓝 (graph U V l y)) :=
    h₀.prodMk_nhds (h₁.prodMk_nhds (h₂.prodMk_nhds h₃))
  have hl := h.toRelations.scaled_limit (hy.differentiableAt one_ne_zero)
    (z := fun n => B n G.vacuum)
    (fun n => ((hB n).vector h).differentiableAt (by simp)) hb s
  rw [he] at hl
  refine ⟨fun n => moved l (B n) s,fun n => ⟨s,4,B n,by norm_num,?_,?_,hB n,rfl⟩,?_⟩
  · rw [Real.exp_log (show 0 < r/4 by positivity),div_mul_cancel₀ _ (by norm_num)]
  · rw [Real.exp_neg,Real.exp_log (show 0 < r/4 by positivity)]
    field_simp
    ring
  refine hl.congr fun n => congrArg (graph U V l) ?_
  exact ((show moved l (B n) s G.vacuum = l s (B n G.vacuum) by
    simpa only [h.fixed_scale] using Radial.moved_apply (U := l) (X := B n) s G.vacuum)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
