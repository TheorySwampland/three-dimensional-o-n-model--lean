module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Nonlinear

/-! Scalar directional derivatives commute with the finite interpolation used in the backward potential equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Finset Reference
open Actual
open Actual.Update.Power (Pair Form extract update update_form)
open Actual.Jet (curve point layers)
open Actual.Ancestor Advance Marginal.Field
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s : ℕ} {K : Channel (width m) A} {p q : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x)

private theorem degree_one {E : Type} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (h : Form 1 f) (a b : E) : HasDerivAt (fun t : ℝ => f (a + t • b)) (f b) 0 := by
  obtain ⟨L,hL⟩ := h (fun i : Bool => if i then a else b)
  have he (r t : ℝ) : f (r • a + t • b) =
      ∑ i : Fin 1 → Bool, (if i 0 then r else t) * L i := by
    simpa using hL (fun i => if i then r else t)
  have hf (t : ℝ) : f (a+t • b) = f a + t * f b := by
    have h₁ := he 1 t
    have h₂ := he 1 0
    have h₃ := he 0 1
    simp only [one_smul,zero_smul,zero_add,add_zero] at h₁ h₂ h₃
    rw [h₁,h₂,h₃,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases i 0 <;> simp
  simp_rw [hf]
  simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (f b)).const_add (f a)

def mix (u v : ℕ → Pair A s) (t : ℝ) (n : ℕ) := u n + t • v n

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem curve_mix (u v : ℕ → Pair A s) (n : ℕ) (a t : ℝ) :
    curve (mix u v a) n t = curve u n t + a • curve v n t := by
  simp only [curve,mix,smul_add,sum_add_distrib,smul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => smul_comm _ _ _)

def slot (f : Reverse.Test A s) : Pair A s →ₗ[ℝ] ℝ :=
  (LinearMap.applyₗ f).comp (LinearMap.snd ℝ _ _)

theorem first (u v : Pair A s) (f : Reverse.Test A s) :
    HasDerivAt (fun t : ℝ => (update hc hp hq s 0 (u + t • v)).2 f)
      ((update hc hp hq s 0 v).2 f) 0 :=
  degree_one ((update_form hc hp hq s 0).map (slot f)) u v

theorem marked (u v : Pair A s) (f : Reverse.Test A s) (d : ℕ) :
    HasDerivAt (fun t : ℝ => (update hc hp hq s d (u + t • v)).2 f)
      ((Potential.direction hc hp hq s d (u,v)).2 f) 0 := by
  have h := Potential.Variation.tangent ((update_form hc hp hq s d).map (slot f)) le_rfl u v
  simpa only [Potential.direction,extract,LinearMap.sum_apply,LinearMap.smul_apply]
    using! h

theorem extract_marked (u v : ℕ → Pair A s) (f : Reverse.Test A s) (d n : ℕ) :
    HasDerivAt (fun a : ℝ => (extract ((n+1)^2) (n+1)
      (fun t => update hc hp hq s d (curve (mix u v a) n t))).2 f)
    ((extract ((n+1)^2) (n+1)
      (fun t => Potential.direction hc hp hq s d (Potential.Perturb.joint u v n t))).2 f) 0 := by
  simp only [extract,Prod.snd_sum,Prod.smul_snd,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,curve_mix,Potential.Perturb.joint]
  exact HasDerivAt.fun_sum fun i _ => (marked hc hp hq _ _ f d).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
