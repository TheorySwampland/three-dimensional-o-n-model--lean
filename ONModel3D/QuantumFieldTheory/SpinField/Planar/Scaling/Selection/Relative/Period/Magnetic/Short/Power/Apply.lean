module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Polynomial
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Apply a scalar analytic germ at the real residue of a formal
parameter. Zero-dimensional parameter spaces are included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Power

open Filter MvPowerSeries
open Reference.Substitution (Realizes realizes_mon mon)
open scoped Topology

variable {σ : Type} (t : MvPowerSeries σ ℝ) {f g : ℝ → ℝ}

def change (_ : Unit) := t - C (constantCoeff t)

theorem centered (i : Unit) : constantCoeff (change t i) = 0 := by
  rw [change,map_sub,constantCoeff_C,sub_self]

def shift (x : Unit → ℝ) := constantCoeff t + x ()

theorem shift_zero : shift t 0 = constantCoeff t := add_zero _

theorem shift_analytic : AnalyticAt ℝ (shift t) 0 :=
  analyticAt_const.add ((ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).analyticAt 0)

def lift (f : ℝ → ℝ) := subst (change t) (Germ.formal (f ∘ shift t))

theorem initial (f : ℝ → ℝ) : constantCoeff (lift t f) = f (constantCoeff t) := by
  let z := Germ.formal (f ∘ shift t)
  have hs := hasSubst_of_constantCoeff_zero (centered t)
  have h := constantCoeff_subst_eq_zero hs (centered t)
    (show constantCoeff (z-C (constantCoeff z)) = 0 by rw [map_sub,constantCoeff_C,sub_self])
  rw [subst_sub hs,subst_C,map_sub,constantCoeff_C,sub_eq_zero] at h
  exact h.trans ((Germ.constant _).trans (congrArg f (shift_zero t)))

theorem of_const (a : ℝ) : lift t (fun _ => a) = C a := by
  change subst _ (Germ.formal (fun _ : Unit → ℝ => a)) = _
  rw [(Germ.realized analyticAt_const).unique (Realizes.const a),subst_C]

theorem identity : lift t (fun x => x) = t := by
  have h : Realizes (X () : MvPowerSeries Unit ℝ) (fun x => x ()) := by
    have hm : mon (Finsupp.single () 1) = fun x : Unit → ℝ => x () := by
      funext x
      simp [mon]
    rw [← hm]
    exact realizes_mon _
  have he := (Germ.realized (shift_analytic t)).unique ((Realizes.const (constantCoeff t)).add h)
  change subst (change t) (Germ.formal (shift t)) = _
  have hs := hasSubst_of_constantCoeff_zero (centered t)
  rw [he,subst_add hs,subst_C,subst_X hs,change,add_sub_cancel]

theorem congr (h : f =ᶠ[𝓝 (constantCoeff t)] g) : lift t f = lift t g := by
  have ht : Tendsto (shift t) (𝓝 0) (𝓝 (constantCoeff t)) :=
    (shift_analytic t).continuousAt.tendsto.mono_right (le_of_eq (congrArg nhds (shift_zero t)))
  exact congrArg (subst (change t)) (Germ.congr (h.comp_tendsto ht))

theorem mul (hf : AnalyticAt ℝ f (constantCoeff t)) (hg : AnalyticAt ℝ g (constantCoeff t)) :
    lift t (fun x => f x * g x) = lift t f * lift t g := by
  change subst _ (Germ.formal (fun x => (f ∘ shift t) x * (g ∘ shift t) x)) = _
  rw [Germ.formal_mul (hf.comp_of_eq (shift_analytic t) (shift_zero t))
    (hg.comp_of_eq (shift_analytic t) (shift_zero t)),subst_mul (hasSubst_of_constantCoeff_zero (centered t))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Power
end
