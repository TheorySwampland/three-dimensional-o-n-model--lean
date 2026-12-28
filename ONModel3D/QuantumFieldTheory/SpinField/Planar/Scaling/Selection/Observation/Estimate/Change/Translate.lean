module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Standard

/-! # Second moments of the translated entries on both lattice laws -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh (Local)
open Stress.Fixed.Construction.Mesh.Grid (Law Input Controlled)
open Displacement
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

variable {ν : Law} {U : Raw} {r k l : ℕ} {B ℓ M : ℝ}

/-- The support on the original lattice moves with the readout. -/
def Translates (ν : Law) (U : Raw) (r : ℕ) (B : ℝ) : Prop :=
  ∀ l : ℕ, ∀ v ∈ box l, ∀ i j, Controlled ν (r+l) B (move v (fun σ => U σ i j))

open Stress.Fixed.Construction.Mesh.Grid

theorem net_translates (hν : IsFreeBoundaryState betaChi ν) (W : Window) (H : Marks)
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) :
    Translates ν (Net.reading W ν H k ℓ M) (Net.reach ℓ M)
      (entryPrice W k 2 * ℓ⁻¹ ^ 3 * M ^ 24) := by
  intro l v hv i j
  have h := controlled_tensor hν (Net.scalars_controlled W H hν hk hℓ hM) i j
  have hB := entryPrice_pos W hk 2
  refine ⟨by positivity, h.bounded.translate v, (h.inBox.move hν hv).dependsOn, ?_⟩
  intro μ hμ
  obtain ⟨hi,ha⟩ := entry_translate_lp hν W H hk hℓ hM (by decide : 1 ≤ 2) hv hμ i j
  norm_num only [Nat.cast_ofNat] at hi ha
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hi.aestronglyMeasurable] at ha
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs,
    ← one_div, ← Real.sqrt_eq_rpow] at ha
  simpa only [one_div] using! (Real.sqrt_le_iff.mp ha).2

theorem Translates.average (h : Translates ν U r B) (l : ℕ) (i j : Fin 3) :
    Controlled ν (r+l) B (fun σ => smooth l U σ i j) := by
  have hz : (0 : Site) ∈ box l := mem_box_norm.mpr (by simp)
  have hc : 0 < ((box l).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,hz⟩)
  have ht := Controlled.sum (fun u : ↥(box l) => move u.val (fun σ => U σ i j))
    (h l 0 hz i j).nonneg (fun u => h l u.val u.property i j)
  have hf := ht.mul (((box l).card : ℝ)⁻¹)
  rw [Fintype.card_coe, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel_left₀ hc.ne'] at hf
  convert hf using 1
  funext σ
  rw [smooth,average_apply]
  exact congrArg (_ * ·) (Finset.sum_attach (box l)
    (fun u => move u (fun τ => U τ i j) σ)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
