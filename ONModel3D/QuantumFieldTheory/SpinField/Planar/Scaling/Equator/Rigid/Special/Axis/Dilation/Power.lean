module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Tube
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! The energy of a heated vector in the null directions. Heat in time is
the product of the heats along two opposite null axes, so a heated vector
lies in the domain of both generators, and the two energies add up to the
energy in time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Modular.Inclusion (Ground)
open Complex Set Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {p q : Point} {x : E}

/-- The energy of x along the direction p. -/
def power (T : Translation E) (p : Point) (x : E) : ℝ :=
  (⟪x, energy (along T p) x⟫_ℂ).re

/-- The scalar orbit reads the energy. -/
theorem power_derivative (hx : x ∈ (along T p).generatorDomain) :
    HasDerivAt (fun s : ℝ => (⟪x, T.op (s • p) x⟫_ℂ).im) (power T p x) 0 := by
  have hd := HasDerivAt.inner ℂ (hasDerivAt_const (0:ℝ) x) (hasDerivAt_energy (along T p) hx)
  simpa only [Function.comp_def, imCLM_apply, inner_zero_left, add_zero, inner_smul_right,
    I_mul_im, along_apply, power] using imCLM.hasFDerivAt.comp_hasDerivAt 0 hd

theorem power_add (hp : x ∈ (along T p).generatorDomain) (hq : x ∈ (along T q).generatorDomain)
    (h : x ∈ (along T (p+q)).generatorDomain) :
    power T (p+q) x = power T p x + power T q x := by
  have hn : HasDerivAt (fun s : ℝ => T.op ((-s) • p) x) (-(I • energy (along T p) x)) 0 := by
    have hd : HasDerivAt (fun s : ℝ => (along T p).U s x) (I • energy (along T p) x) (-(0:ℝ)) := by
      simpa only [neg_zero] using hasDerivAt_energy (along T p) hp
    have hc := hd.scomp (h := fun s : ℝ => -s) 0 (hasDerivAt_id' (0:ℝ)).neg
    rw [neg_smul, one_smul] at hc
    exact hc
  have hd := HasDerivAt.inner ℂ hn (hasDerivAt_energy (along T q) hq)
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have he (s : ℝ) : ⟪T.op ((-s) • p) x, (along T q).U s x⟫_ℂ = ⟪x, T.op (s • (p+q)) x⟫_ℂ := by
    have hiso := (LinearIsometry.mk (T.op (s • p)).toLinearMap
      (fun z => (T.iso (s • p)).norm_map_of_map_zero (map_zero _) z)).inner_map_map
        (T.op ((-s) • p) x) (T.op (s • q) x)
    have hz : T.op (s • p) (T.op ((-s) • p) x) = x := by
      rw [neg_smul]
      exact DFunLike.congr_fun (T.mul_neg _) x
    change ⟪T.op (s • p) (T.op ((-s) • p) x), T.op (s • p) (T.op (s • q) x)⟫_ℂ = _ at hiso
    rw [hz] at hiso
    rw [along_apply, ← hiso, smul_add, T.add]
    rfl
  simp only [Function.comp_def, he, imCLM_apply] at hi
  rw [(power_derivative h).unique hi]
  have hr : (⟪energy (along T p) x, x⟫_ℂ).re = (⟪x, energy (along T p) x⟫_ℂ).re := by
    rw [← inner_conj_symm, conj_re]
  simp only [zero_smul, neg_zero, T.zero, one_apply_eq_self, along_apply, inner_neg_left,
    inner_smul_left, inner_smul_right, conj_I, neg_mul, neg_neg, add_im, I_mul_im, power, hr]
  ring

/-- Continuation makes heated vectors differentiable along the axis. -/
theorem Continues.mem {A : TubeAxis E} {U : OneParameterUnitaryGroup E} (h : Continues A U)
    {t : ℝ} (ht : 0 < t) (x : E) : A.act (vertical t) x ∈ U.generatorDomain := by
  have hz : 0 < (vertical t).im := by simpa using ht
  have hd := (((A.upper x).hol.differentiableAt
    ((isOpen_lt continuous_const continuous_im).mem_nhds hz)).hasDerivAt)
  have hs : HasDerivAt (fun s : ℝ => vertical t + (s : ℂ)) 1 0 := by
    simpa using (ofRealCLM.hasDerivAt (x := 0)).const_add (vertical t)
  have hh : HasDerivAt (fun w => A.act w x) (deriv (fun w => A.act w x) (vertical t))
      (vertical t + ((0 : ℝ) : ℂ)) := by simpa using hd
  have hc := hh.scomp (h := fun s : ℝ => vertical t + (s : ℂ)) 0 hs
  refine mem_generatorDomain_of_hasDerivAt U (v := deriv (fun w => A.act w x) (vertical t)) ?_
  simpa only [Function.comp_def, one_smul, h.add_real hz.le, h.commute hz.le] using hc

theorem null_add (θ : ℝ) : rotate θ (0,0,1) + rotate (θ+Real.pi) (0,0,1) = unit := by
  simp only [rotate_apply, ofSpaceTime, unit, Real.cos_add_pi, Real.sin_add_pi]
  ext <;> simp <;> ring

namespace Space

variable (h : Space G T R)

include h

private theorem factor (hp : Future T p) (hq : Future T q) (he : p + q = unit) {t : ℝ}
    (ht : 0 < t) (x : E) : h.heat.T t x ∈ (along T p).generatorDomain := by
  obtain ⟨A,ha⟩ := hp
  obtain ⟨B,hb⟩ := hq
  have hA : Continues A (along T p) := ha
  have hf : h.heat.T t x = A.act (vertical t) (B.act (vertical t) x) := by
    change h.clock.act (vertical t) x = _
    refine ((h.clock.upper x).unique (A.product (B.upper x)) (fun s => ?_) (by simpa using ht.le))
    rw [h.clock_continues, along_apply, ha, hb, ← he, smul_add, T.add]
    rfl
  rw [hf]
  exact hA.mem ht _

theorem heat_time {t : ℝ} (ht : 0 < t) (x : E) :
    h.heat.T t x ∈ (along T unit).generatorDomain := h.clock_continues.mem ht x

theorem heat_null (θ : ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    h.heat.T t x ∈ (along T (rotate θ (0,0,1))).generatorDomain :=
  h.factor (h.future_null θ) (h.future_null (θ+Real.pi)) (null_add θ) ht x

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
