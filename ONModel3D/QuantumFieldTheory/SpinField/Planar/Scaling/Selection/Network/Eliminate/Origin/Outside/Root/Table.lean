module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Dense

/-! Positive vectors on the true plane can be approximated by
nonnegative tables on finite digit sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (Bit word)
open Scaling.Equator.Plane.Bridge (Config Row hit)
open scoped Classical

variable (ν : ProbabilityMeasure Config) {s : Finset Bit}

/-- Interpret a finite real table in the true time-zero plane. -/
def rootTable (f : Row s → ℝ) : Light.Plane.Whole ν :=
  ∑ w : Row s, (f w : ℂ) • Light.Plane.atom ν w

theorem rootTable_ae (f : Row s → ℝ) : ⇑(rootTable ν f).val =ᵐ[ν.toMeasure]
    fun σ => (f (readPattern s (word σ)) : ℂ) := by
  have he (w : Row s) :
      ⇑((f w : ℂ) • (Light.Plane.atom ν w).val) =ᵐ[ν.toMeasure]
        fun σ => (f w : ℂ) * (hit w).indicator (fun _ => (1 : ℂ)) σ :=
    (Lp.coeFn_smul _ _).trans ((Light.Plane.atom_ae ν w).mono fun σ hσ => by
      rw [Pi.smul_apply,hσ,smul_eq_mul])
  unfold rootTable
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  have hsum := Lp.coeFn_fun_finsetSum univ
    (fun w : Row s => (f w : ℂ) • (Light.Plane.atom ν w).val)
  filter_upwards [hsum,ae_all_iff.mpr he] with σ hσ hw
  rw [hσ,Finset.sum_congr rfl (fun w _ => hw w)]
  rw [sum_eq_single (readPattern s (word σ))]
  · rw [Set.indicator_of_mem (show σ ∈ hit (readPattern s (word σ)) from rfl),mul_one]
  · intro w _ hw'
    rw [Set.indicator_of_notMem (show σ ∉ hit w from fun h => hw' h.symm),mul_zero]
  · simp

theorem rootTable_dense (u : Light.Plane.Whole ν)
    (hu : ∀ᵐ σ ∂ν.toMeasure, ∃ t : ℝ, 0 ≤ t ∧ u.val σ = (t : ℂ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset Bit) (f : Row s → ℝ), (∀ w, 0 ≤ f w) ∧ ‖rootTable ν f - u‖ < δ := by
  have hmem : u ∈ (Submodule.span ℂ
      {v | ∃ (s : Finset Bit) (x : Row s), Light.Plane.atom ν x = v}).topologicalClosure := by
    rw [Light.Plane.atom_dense]
    trivial
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  obtain ⟨s,a,ha⟩ := Recovery.Plane.Hole.Dense.table_of_span ν hv
  let f (x : Row s) := ‖a x‖
  refine ⟨s,f,fun _ => norm_nonneg _,lt_of_le_of_lt (b := ‖v-u‖) ?_ ?_⟩
  · change ‖(rootTable ν f).val - u.val‖ ≤ ‖v.val - u.val‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (rootTable ν f).val u.val,Lp.coeFn_sub v.val u.val,
      rootTable_ae ν f,ha,hu] with σ h₁ h₂ h₃ h₄ h₅
    obtain ⟨t,ht,he⟩ := h₅
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,he]
    change ‖((‖a (readPattern s (word σ))‖ : ℝ) : ℂ) - (t : ℂ)‖ ≤ _
    calc
      _ = |‖a (readPattern s (word σ))‖ - ‖(t : ℂ)‖| := by
        rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          Complex.norm_real t,Real.norm_of_nonneg ht]
      _ ≤ _ := abs_norm_sub_norm_le _ _
  · rw [dist_comm,dist_eq_norm] at hd
    exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
