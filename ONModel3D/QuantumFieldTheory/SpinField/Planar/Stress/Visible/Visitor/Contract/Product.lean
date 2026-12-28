module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Integral

/-!
# Integrals on successive products of unit shells
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {k : ℕ} {x : Point 2} {u : Config 2 k}

theorem shell_cons : (Fin.cons x u : Config 2 (k+1)) ∈ shell (k+1) ↔
    x ∈ unitShell ∧ u ∈ shell k := by
  refine ⟨fun h => ⟨h 0,fun i => h i.succ⟩,fun h i => ?_⟩
  cases i using Fin.cases with
  | zero => exact h.1
  | succ i => exact h.2 i

theorem shell_integral {F : Config 2 (k+1) → ℝ} (h : IntegrableOn F (shell (k+1))) :
    (∫ u in shell (k+1), F u) =
      ∫ u in shell k, ∫ x in unitShell, F (Fin.cons x u) := by
  let H := (shell (k+1)).indicator F
  have hi : Integrable H := (integrable_indicator_iff (compact_shell _).measurableSet).mpr h
  have hm := (volume_preserving_piFinSuccAbove (n := k) (fun _ => Point 2) 0).symm
  have hc : Integrable (fun p : Point 2 × Config 2 k => H (Fin.cons p.1 p.2)) := by
    simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero'] using
        (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  rw [← integral_indicator (compact_shell (k+1)).measurableSet, ← ContactGrid.integral_cons H]
  refine (integral_prod_symm _ hc).trans ?_
  rw [← integral_indicator (compact_shell k).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ shell k
  · rw [Set.indicator_of_mem hv, ← integral_indicator compact_unitShell.measurableSet]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [H,Set.indicator,shell_cons,hv])
  · simp [H,Set.indicator,shell_cons,hv]

theorem integral_limit {F : ℝ → Config 2 k → ℝ} {f : Config 2 k → ℝ}
    (hf : IntegrableOn f (shell k))
    (hF : ∀ᶠ t in 𝓝[>] (0:ℝ), IntegrableOn (F t) (shell k))
    (hu : TendstoUniformlyOn F f (𝓝[>] (0:ℝ)) (shell k)) :
    Tendsto (fun t => ∫ u in shell k, F t u) (𝓝[>] (0:ℝ)) (𝓝 (∫ u in shell k, f u)) := by
  have hm := compact_shell k
  have hi : IntegrableOn (fun _ : Config 2 k => (1:ℝ)) (shell k) :=
    integrableOn_const hm.measure_lt_top.ne
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖+1)
    (hF.mono fun _ h => h.1) ?_ (hf.norm.add hi) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with t ht
    filter_upwards [ae_restrict_mem hm.measurableSet] with u h
    have hd := ht u h
    rw [dist_eq_norm] at hd
    linarith [norm_sub_le (f u) (F t u),norm_le_norm_sub_add (F t u) (f u),
      norm_sub_rev (F t u) (f u)]
  · filter_upwards [ae_restrict_mem hm.measurableSet] with u h using hu.tendsto_at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
