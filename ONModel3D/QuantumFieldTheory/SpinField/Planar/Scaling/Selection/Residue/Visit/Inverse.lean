module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Univariate
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Invert the fixed magnetic column map. The lower bound is first
passed from the moving linear coefficient to the derivative of the
reference table, using stationary contact through degree one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Meet
open scoped Topology

variable {σ X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter σ} {w : σ → ℝ} {m : ℕ}
    {u : σ → FormalMultilinearSeries ℝ X X} {raw : σ → FormalMultilinearSeries ℝ X V}
    {φ : σ → FormalMultilinearSeries ℝ X E} {Y : σ → FormalMultilinearSeries ℝ E V}
    {g : σ → FormalMultilinearSeries ℝ E E} {P : V →L[ℝ] E}

/-- At a fixed degree, the bounded multiplier times the drift vanishes
whenever every drift coefficient through that degree tends to zero. -/
theorem correction_vanishes (h : Multiple l w raw u) (hw : Tendsto w l (𝓝 0)) (v : X)
    (hu : ∀ j ≤ m, Tendsto (fun s => u s j (fun _ => v)) l (𝓝 0)) :
    Tendsto (fun s => raw s m (fun _ => v)) l (𝓝 0) := by
  obtain ⟨A, ha, he⟩ := h
  have ht : Tendsto (fun s => productTerm A u s v m) l (𝓝 0) := by
    have hz : (∑ _j ∈ Finset.range (m+1), (0 : V)) = 0 := Finset.sum_const_zero
    rw [← hz]
    apply tendsto_finsetSum
    intro j _
    exact (hu (m-j) (Nat.sub_le _ _)).op_zero_isBoundedUnder_le
      (ha.term_le j (fun _ => v)).isBoundedUnder_le (fun x L => L x)
        (fun x L => (L.le_opNorm _).trans_eq (mul_comm _ _))
  obtain ⟨C, _, hc⟩ := he m 1
  have hd : Tendsto (fun s => raw s m (fun _ => v) - productTerm A u s v m) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hc.mono fun _ h => h v)
    simpa only [zero_pow one_ne_zero, mul_zero, zero_mul] using
      (((hw.pow 1).const_mul C).mul_const (‖v‖ ^ m))
  simpa only [sub_add_cancel, zero_add] using hd.add ht

variable {Z : X → V}

def magnetic (P : V →L[ℝ] E) (Z : X → V) (x : X) : E := P (Z x - Z 0)

theorem first_coefficient (hz : AnalyticAt ℝ Z 0) (v : X) {a : ℕ → V}
    (ha : Expands (fun t => Z (t • v)) a) : a 1 = fderiv ℝ Z 0 v := by
  have ht : AnalyticAt ℝ (fun t : ℝ => t • v) 0 := analyticAt_id.smul analyticAt_const
  obtain ⟨p, hp⟩ := hz.comp_of_eq ht (zero_smul _ _)
  have he : Expands (fun t => Z (t • v)) p.coeff := by
    simpa only [Expands, zero_add, Function.comp_apply] using hasFPowerSeriesAt_iff.mp hp
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  rw [ha.unique he .rfl]
  exact hp.hasDerivAt.unique
    (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (zero_smul _ _).symm)

theorem first_limit (c : Coordinates l w P raw u φ Y g)
    (hw : Tendsto w l (𝓝 0)) (hz : AnalyticAt ℝ Z 0) (v : X)
    (hu : ∀ j ≤ 1, Tendsto (fun s => u s j (fun _ => v)) l (𝓝 0))
    (hr : ∃ a, Expands (fun t => Z (t • v)) a ∧
      Tendsto (fun s => raw s 1 (fun _ => v)) l (𝓝 (a 1))) :
    Tendsto (fun s => φ s 1 (fun _ => v)) l (𝓝 (P (fderiv ℝ Z 0 v))) := by
  obtain ⟨a, ha, hl⟩ := hr
  rw [first_coefficient hz v ha] at hl
  have ht := (correction_vanishes c.correction hw v hu).add hl
  simp only [FormalMultilinearSeries.sub_apply, _root_.sub_apply, sub_add_cancel, zero_add] at ht
  exact ((P.continuous.tendsto _).comp ht).congr
    (fun s => (c.project s 1 zero_lt_one v).symm)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

/-- The inverse and the Jacobian are fixed before choosing a short
path or taking any further subsequence of the visits. -/
theorem exists_inverse [l.NeBot] (c : Coordinates l w P raw u φ Y g)
    (hw : Tendsto w l (𝓝 0)) (hz : AnalyticAt ℝ Z 0)
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (hu : ∀ v : X, ∀ j ≤ 1, Tendsto (fun s => u s j (fun _ => v)) l (𝓝 0))
    (hr : ∀ v : X, ∃ a, Expands (fun t => Z (t • v)) a ∧
      Tendsto (fun s => raw s 1 (fun _ => v)) l (𝓝 (a 1))) :
    ∃ (J : X ≃L[ℝ] E) (ψ : E → X),
      (J : X →L[ℝ] E) = P.comp (fderiv ℝ Z 0) ∧
      HasStrictFDerivAt (magnetic P Z) (J : X →L[ℝ] E) 0 ∧
      HasStrictFDerivAt ψ (J.symm : E →L[ℝ] X) 0 ∧ AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, ψ (magnetic P Z x) = x) ∧ (∀ᶠ p in 𝓝 0, magnetic P Z (ψ p) = p) := by
  let A := P.comp (fderiv ℝ Z 0)
  obtain ⟨B, _, hb⟩ := c.inverse
  have hle (v : X) : ‖v‖ ≤ B * ‖A v‖ :=
    ge_of_tendsto ((first_limit c hw hz v (hu v) (hr v)).norm.const_mul B)
      (hb.mono fun _ h => h v)
  have hinj : Function.Injective A.toLinearMap := by
    intro x y he
    have hx := hle (x - y)
    change A x = A y at he
    rw [map_sub, he, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hx
    exact hx
  let J := (A.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
  have hJ : fderiv ℝ (magnetic P Z) 0 = (J : X →L[ℝ] E) :=
    (P.comp_hasFDerivAt (hz.differentiableAt.hasFDerivAt.sub_const (Z 0))).fderiv
  have hm : AnalyticAt ℝ (magnetic P Z) 0 := (P.analyticAt _).comp (hz.sub analyticAt_const)
  have hs := hm.hasStrictFDerivAt
  rw [hJ] at hs
  have h0 : magnetic P Z 0 = 0 := by simp [magnetic]
  have hi := hs.to_localInverse
  have hright := hs.eventually_right_inverse
  have hb₀ := hs.localInverse_apply_image
  have han : AnalyticAt ℝ (hs.localInverse (magnetic P Z) J 0) (magnetic P Z 0) :=
    (hs.toOpenPartialHomeomorph _).analyticAt_symm' hs.mem_toOpenPartialHomeomorph_source hm hJ
  rw [h0] at hi hright hb₀ han
  exact ⟨J, _, rfl, hs, hi, han, hb₀, hs.eventually_left_inverse, hright⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
