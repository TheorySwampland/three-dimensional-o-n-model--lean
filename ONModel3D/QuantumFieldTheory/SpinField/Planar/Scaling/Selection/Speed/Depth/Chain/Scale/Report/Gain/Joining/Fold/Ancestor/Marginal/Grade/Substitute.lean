module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Cut
public import Mathlib.RingTheory.PowerSeries.Log


/-! Build the finite exponential and logarithm by substitution in matched positive-order series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open scoped Classical

variable {n i j : ℕ} {x y : Pair}

def polynomial (n : ℕ) (g : Direction) (f : Direction) :=
  ∑ i ∈ range (n+1), coeff i g • f^i

theorem substitute {g f : Direction} (hf : constantCoeff f = 0) (hj : j ≤ n) :
    coeff j (polynomial n g f) = coeff j (g.subst f) := by
  rw [polynomial,coeff_subst' (HasSubst.of_constantCoeff_zero' hf),
    finsum_eq_sum_of_support_subset _ (s := range (n+1)) ?_,map_sum]
  · exact sum_congr rfl fun _ _ => map_smul _ _ _
  intro i hi
  simp only [Function.mem_support,smul_eq_mul] at hi
  by_contra hu
  have h₀ : j < i := hj.trans_lt (lt_of_not_ge (mt mem_range_succ_iff.mpr hu))
  exact hi (by rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) i) j h₀,mul_zero])

theorem linked.subst (h : linked n x) (g : Direction)
    (hz : constantCoeff x.1 = 0) (hr : ∀ t, constantCoeff (x.2 t) = 0) :
    linked n (g.subst x.1,fun t => g.subst (x.2 t)) := by
  let y : Pair := ∑ i ∈ range (n+1), coeff i g • x^i
  have hy : linked n y := linked.sum fun i _ => (h.pow i).smul _
  refine hy.congr (fun j hj => ⟨?_,fun t => ?_⟩)
  · have he : y.1 = polynomial n g x.1 := by simp [y,polynomial,Prod.fst_sum]
    rw [he]
    exact substitute hz hj
  have he : y.2 t = polynomial n g (x.2 t) := by simp [y,polynomial,Prod.snd_sum,Finset.sum_apply]
  rw [he]
  exact substitute (hr t) hj

theorem linked.log (h : linked n x) (hz : constantCoeff x.1 = 1)
    (hr : ∀ t, constantCoeff (x.2 t) = 1) :
    linked n (logOf x.1,fun t => logOf (x.2 t)) :=
  (h.sub (link (one n))).subst (PowerSeries.log ℝ)
    (by change constantCoeff (x.1-1) = 0; rw [map_sub,hz,map_one,sub_self])
    (fun t => by change constantCoeff (x.2 t-1) = 0; rw [map_sub,hr,map_one,sub_self])

theorem linked.tilt (h : linked n x) (hz : constantCoeff x.1 = 0)
    (hr : ∀ t, constantCoeff (x.2 t) = 0) :
    linked n (Shield.tilt x.1,fun t => Shield.tilt (x.2 t)) :=
  h.subst (PowerSeries.exp ℝ) hz hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
