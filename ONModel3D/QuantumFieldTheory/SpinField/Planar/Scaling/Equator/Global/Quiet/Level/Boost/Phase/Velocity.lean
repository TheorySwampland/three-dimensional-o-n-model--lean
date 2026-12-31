module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Tangent.Boundary
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! The time-zero phase and vacuum boost agree to first order on the tilted exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase

open Critical Filter MeasureTheory Set
open Planar.Recovery.Plane (space project vacuum)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone planeNet_open planeNet_local)
open Fold (op)
open Tangent (symbol)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {G : Ground H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {U V : Motion H} {A B : H →L[ℂ] H} {F L : Field 2 → ℂ} {f : Field 2 → ℝ}
    {s t : ℝ}
local notation "𝓜" => planeNet G.net

open Tangent (weighted weighted_ae)
open Complex (I)

omit [CompleteSpace H] in
theorem aligned {u v : ℝ → H} {x : H} (hu : HasDerivAt u x 0)
    (hv : HasDerivAt v x 0) (he : u 0 = v 0) (t : ℝ) :
    Tendsto (fun n : ℕ => n * dist (u (t/n)) (v (t/n))) atTop (𝓝 0) := by
  by_cases h : t = 0
  · simp [h,he]
  have ht : Tendsto (fun n : ℕ => t/(n:ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_ne_zero h (Nat.cast_ne_zero.mpr hn.ne')
  have hh := (((hu.sub hv).tendsto_slope.comp ht).norm).const_mul |t|
  rw [sub_self,norm_zero,mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply,slope_def_module,Pi.sub_apply,Pi.sub_apply,he,sub_self,sub_zero,sub_zero,
    norm_smul,norm_inv,Real.norm_eq_abs,abs_div,Nat.abs_cast,dist_eq_norm]
  have hh := abs_pos.mpr h
  field_simp

variable {x y z : Lp ℝ 2 Q.toMeasure} {P : ℝ → Motion H}

omit [CompleteSpace H] in
theorem derivative (p : ∀ s, Acts j (symbol f s) (op (P s)))
    (he : MemLp (fun w => Real.exp (y w)) 2 Q.toMeasure)
    (hz : ⇑z =ᵐ[Q.toMeasure] fun w => f w * Real.exp (y w)) :
    HasDerivAt (fun s => P s (j (expVector he))) (I • Dyson.realize j z) 0 ∧
    P 0 (j (expVector he)) = j (expVector he) := by
  let Y := Level.lift he
  choose W hw hu using fun s => p s Y
  let Z := Complex.ofRealCLM.compLpL 2 Q.toMeasure z
  have hZ : ⇑Z =ᵐ[Q.toMeasure] fun w => (f w : ℂ) * Y w := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp' z,hz,lift_ae he] with w h₁ h₂ h₃
    change Z w = (z w : ℂ) at h₁
    rw [h₁,h₂,Complex.ofReal_mul]
    exact congrArg ((f w : ℂ)*·) h₃.symm
  have hm := (Lp.memLp Z).ae_eq hZ
  have hd := Tangent.phase_deriv f Y W hw hm
  rw [show hm.toLp _ = Z from Lp.ext (hm.coeFn_toLp.trans hZ.symm)] at hd
  let L := j.toContinuousLinearMap.comp (project Q)
  have ha := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun s => L (W s)) (L (I • Z)) 0 at ha
  rw [map_smul] at ha
  have hf (s) : P s (j (expVector he)) = L (W s) := hu s
  refine ⟨by simp_rw [hf]; exact ha,?_⟩
  rw [hf,show W 0 = Y from Lp.ext ((hw 0).trans (.of_forall fun w => by simp [symbol]))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase
end
