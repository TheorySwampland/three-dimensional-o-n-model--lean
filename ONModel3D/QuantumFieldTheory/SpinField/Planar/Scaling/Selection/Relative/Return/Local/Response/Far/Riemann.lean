module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Definition
public import UniqueCFT.Analysis.Quadrature.Cell
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.Floor

/-! Lattice sums with a common integrable bound converge to the integral of the
pointwise limit along the cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open MeasureTheory Filter Smooth
open UniqueCFT.Rigidity.Quadrature (cell castIndex)
open scoped Topology

variable {c : ℕ} {f G : (Fin 3 → ℝ) → ℝ}

private def floors (x : Fin 3 → ℝ) : Fin 3 → ℤ := fun i => ⌊x i⌋

private theorem floors_measurable (g : (Fin 3 → ℤ) → ℝ) : Measurable fun x => g (floors x) :=
  (Measurable.of_discrete (f := g)).comp
    (Measurable.of_eval fun i => Int.measurable_floor.comp (measurable_pi_apply i))

private theorem floors_sum {g : (Fin 3 → ℤ) → ℝ} (h : Integrable fun x => g (floors x)) :
    ∫ x, g (floors x) = ∑' z, g z := by
  rw [UniqueCFT.Rigidity.Quadrature.integral_cell h]
  refine tsum_congr fun z => ?_
  have hz (x : Fin 3 → ℝ) (hx : x ∈ cell) : g (floors (castIndex z+x)) = g z := by
    refine congrArg g (funext fun i => ?_)
    have hi := hx i (Set.mem_univ i)
    change ⌊(z i:ℝ)+x i⌋ = z i
    rw [Int.floor_intCast_add,Int.floor_eq_zero_iff.mpr hi,add_zero]
  rw [setIntegral_congr_fun UniqueCFT.Rigidity.Quadrature.measurable_cell hz,setIntegral_const,
    Measure.real,UniqueCFT.Rigidity.Quadrature.volume_cell,ENNReal.toReal_one,one_smul]

private theorem snap_floors (n : ℕ) (x : Fin 3 → ℝ) :
    Grid.snap c n x = floors ((c:ℝ)^n • x) := rfl

theorem snap_sum (hc : 0 < c) (n : ℕ) {g : (Fin 3 → ℤ) → ℝ}
    (h : Integrable fun x => g (Grid.snap c n x)) :
    ∫ x, g (Grid.snap c n x) = ((c:ℝ)^(3*n))⁻¹ * ∑' z, g z := by
  have hp : (c:ℝ)^n ≠ 0 := by positivity
  have hi : Integrable fun x => g (floors x) := (integrable_comp_smul_iff volume _ hp).mp h
  have hs := Measure.integral_comp_smul volume (fun x => g (floors x)) ((c:ℝ)^n)
  rw [floors_sum hi,Module.finrank_fin_fun,← pow_mul,mul_comm n 3,abs_of_pos (by positivity),
    smul_eq_mul] at hs
  exact hs

theorem grid_integrable {g : ℕ → (Fin 3 → ℤ) → ℝ} (hG : Integrable G)
    (hb : ∀ᶠ n in atTop, ∀ x, |g n (Grid.snap c n x)| ≤ G x)
    (hl : ∀ᵐ x, Tendsto (fun n => g n (Grid.snap c n x)) atTop (𝓝 (f x))) : Integrable f := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => g n (Grid.snap c n x)) volume :=
    ((floors_measurable (g n)).comp (measurable_const_smul ((c:ℝ)^n))).aestronglyMeasurable
  refine hG.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) (hl.mono fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact le_of_tendsto hx.abs (hb.mono fun n hn => hn x)

theorem grid_dominated (hc : 0 < c) {g : ℕ → (Fin 3 → ℤ) → ℝ} (hG : Integrable G)
    (hb : ∀ᶠ n in atTop, ∀ x, |g n (Grid.snap c n x)| ≤ G x)
    (hl : ∀ᵐ x, Tendsto (fun n => g n (Grid.snap c n x)) atTop (𝓝 (f x))) :
    Tendsto (fun n => ((c:ℝ)^(3*n))⁻¹ * ∑' z, g n z) atTop (𝓝 (∫ x, f x)) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => g n (Grid.snap c n x)) volume :=
    ((floors_measurable (g n)).comp (measurable_const_smul ((c:ℝ)^n))).aestronglyMeasurable
  refine (tendsto_integral_filter_of_dominated_convergence G (.of_forall hm)
    (hb.mono fun n hn => .of_forall fun x => ?_) hG hl).congr' (hb.mono fun n hn => ?_)
  · rw [Real.norm_eq_abs]
    exact hn x
  · exact snap_sum hc n (hG.mono' (hm n) (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hn x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
