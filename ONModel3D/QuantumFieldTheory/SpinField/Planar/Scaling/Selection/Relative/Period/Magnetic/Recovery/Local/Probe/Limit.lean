module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Probe


/-! Convergence in operator norm of the occupied derivative probe along a moving analytic branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Probe

open Network Network.Flow Module Filter
open UniqueCFT.Rigidity.Arc (Jet)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Classical Topology

variable {κ A : Type} {F : Network.Flow.Frame κ} {u : ℝ} {n k : ℕ} [Fintype A]
    (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (hu₀ : 0 < u)
    (U : Values n (A → Mass F u)) (w : Letter.Pattern A)
    (t : Values n (Table.Map (Flow.Slot.Local F u))) (L : Dual ℝ (Jet ℂ n))


theorem continuous_slot {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y) (i : Fin k) :
    Continuous (fun v => f.toContinuousLinearMap v i) := by
  let e := ContinuousLinearMap.single ℝ (fun _ : Fin k => X) i
  have he : (fun v => f.toContinuousLinearMap v i) =
      fun v => (fderiv ℝ f v).comp e := by
    funext v
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply,(f.hasFDerivAt v).fderiv,
      ContinuousMultilinearMap.linearDeriv_apply,Finset.sum_eq_single i]
    · change f (Function.update v i x) = f (Function.update v i ((Pi.single i x : Fin k → X) i))
      rw [Pi.single_eq_same]
    · intro j _ hj
      change f (Function.update v j ((Pi.single i x : Fin k → X) j)) = 0
      rw [Pi.single_eq_of_ne hj]
      exact f.map_coord_zero j (Function.update_self _ _ _)
    exact fun h => (h (Finset.mem_univ _)).elim
  rw [he]
  have hh : Continuous (fderiv ℝ f) := continuous_iff_continuousAt.mpr fun _ =>
    f.analyticAt.fderiv.continuousAt
  exact hh.clm_comp continuous_const

theorem continuous_vary (B : Layout F u u k) (c : Fin k → A) (i : Fin k) :
    Continuous (fun U : Values n (A → Mass F u) => vary η hA hu U B c i) := by
  refine (ContinuousLinearMap.piEquivL ℝ (Values n (A → Mass F u))
    (fun _ : Index n => Mass F u)).continuous.comp ?_
  refine continuous_pi fun j => continuous_finsetSum _ fun σ _ => ?_
  have hh : Continuous (fun U : Values n (A → Mass F u) => fun l => U (σ l) (c l)) :=
    continuous_pi fun l => (continuous_apply (c l)).comp (continuous_apply (σ l))
  have h₀ : Continuous (fun U => row η hA hu U B c i σ) :=
    ((continuous_slot (B.product η hA hu) i).comp hh).clm_comp continuous_const
  exact (continuous_const (y := component j (factor σ))).smul h₀

theorem insertion_limit {X : ℕ → Values n (A → Mass F u)}
    (h : Tendsto X atTop (𝓝 U)) (i : Site) :
    Tendsto (fun j => insertion η hA hu hu₀ (X j) w t L i)
      atTop (𝓝 (insertion η hA hu hu₀ U w t L i)) := by
  by_cases hi : i ∈ w.1
  · simp_rw [insertion_mem η hA hu hu₀ _ w t L hi,occupied]
    have h₀ := continuous_vary (n := n) η hA hu ((chamber F hu₀ w.1 0).layout hu)
      (labels w) (w.1.equivFin ⟨i,hi⟩)
    have ht := (continuous_const (y := Radial.observe t L)).clm_comp h₀
    exact (ht.tendsto U).comp h
  simp_rw [insertion_out η hA hu hu₀ _ w t L hi]
  exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Probe
end
