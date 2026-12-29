module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Fubini for finite ordered products of strongly integrated operators. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {A : Fin k → ℝ → E →L[ℂ] E} {K : Fin k → Set ℝ}

theorem operator_product_integrable
    (hc : ∀ i, Continuous (fun p : ℝ × E => A i p.1 p.2))
    (hK : ∀ i, IsCompact (K i)) (hz : ∀ i t, t ∉ K i → A i t = 0) (x : E) :
    Integrable (fun u : Fin k → ℝ => (List.ofFn (fun i => A i (u i))).prod x) := by
  let P (u : Fin k → ℝ) := (List.ofFn (fun i => A i (u i))).prod x
  have hP : Continuous P := by
    unfold P
    clear hK hz
    induction k with
    | zero => simp only [List.ofFn_zero,List.prod_nil,one_apply_eq_self]; exact continuous_const
    | succ n ih =>
      simp only [List.ofFn_succ,List.prod_cons,mul_apply_eq_comp]
      have ht : Continuous (fun u : Fin (n+1) → ℝ => (List.ofFn (fun i : Fin n => A i.succ (u i.succ))).prod x) :=
        (ih (A := Fin.tail A) (K := Fin.tail K) (fun i => hc i.succ)).comp
          (show Continuous (fun u : Fin (n+1) → ℝ => Fin.tail u) from
            continuous_pi fun i => continuous_apply i.succ)
      exact (hc 0).comp ((continuous_apply 0).prodMk ht)
  refine hP.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_pi_infinite hK) fun u hu i => ?_)
  by_contra hn
  have hmem : 0 ∈ List.ofFn (fun j => A j (u j)) := List.mem_ofFn.mpr ⟨i,hz i (u i) hn⟩
  exact hu (by simp only [P,List.prod_eq_zero hmem,zero_apply])

theorem operator_product_integral [CompleteSpace E] (Abar : Fin k → E →L[ℂ] E)
    (hc : ∀ i, Continuous (fun p : ℝ × E => A i p.1 p.2))
    (hK : ∀ i, IsCompact (K i)) (hz : ∀ i t, t ∉ K i → A i t = 0)
    (ha : ∀ i x, Abar i x = ∫ t, A i t x) (x : E) :
    (∫ u : Fin k → ℝ, (List.ofFn (fun i => A i (u i))).prod x) = (List.ofFn Abar).prod x := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil,one_apply_eq_self]
    have hmass : (∫ _ : Fin 0 → ℝ, (1:ℝ)) = 1 := by
      simpa only [Finset.univ_eq_empty,Finset.prod_empty] using
        integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 0 => ℝ) (fun _ _ => (1:ℝ))
    calc
      _ = ∫ _ : Fin 0 → ℝ, (1:ℝ) • x := by simp only [one_smul]
      _ = _ := by rw [integral_smul_const,hmass,one_smul]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have he : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove _ _
    let H (u : Fin (n+1) → ℝ) := (List.ofFn (fun i => A i (u i))).prod x
    let J (u : Fin n → ℝ) := (List.ofFn (fun i => A i.succ (u i))).prod x
    let P (p : ℝ × (Fin n → ℝ)) := A 0 p.1 (J p.2)
    have hs (p : ℝ × (Fin n → ℝ)) : H (e.symm p) = P p := by
      have h₀ : e.symm p 0 = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
      have ht (i : Fin n) : e.symm p i.succ = p.2 i := by
        have hi := congrFun (congrArg Prod.snd (e.apply_symm_apply p)) i
        change e.symm p ((0 : Fin (n+1)).succAbove i) = p.2 i at hi
        simpa only [Fin.zero_succAbove] using hi
      simp only [H,P,J,List.ofFn_succ,List.prod_cons,mul_apply_eq_comp,h₀,ht]
    have hHi : Integrable H := operator_product_integrable hc hK hz x
    have hPi : Integrable P ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      ((he.symm e).integrable_comp_of_integrable hHi).congr (.of_forall hs)
    have hJ : Integrable J :=
      operator_product_integrable (A := Fin.tail A) (K := Fin.tail K)
        (fun i => hc i.succ) (fun i => hK i.succ) (fun i => hz i.succ) x
    have hi : (∫ u, J u) = (List.ofFn (Fin.tail Abar)).prod x :=
      ih (A := Fin.tail A) (K := Fin.tail K) (Fin.tail Abar) (fun i => hc i.succ)
        (fun i => hK i.succ) (fun i => hz i.succ) (fun i => ha i.succ)
    calc
      _ = ∫ p, H (e.symm p) ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
        ((he.symm e).integral_comp' H).symm
      _ = ∫ t, ∫ u, P (t,u) := by
        simp_rw [hs]
        exact integral_prod P hPi
      _ = ∫ t, A 0 t ((List.ofFn (Fin.tail Abar)).prod x) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        change (∫ u, A 0 t (J u)) = _
        exact (((A 0 t).restrictScalars ℝ).integral_comp_comm hJ).trans (congrArg (A 0 t) hi)
      _ = _ := by
        rw [← ha,List.ofFn_succ,List.prod_cons]
        rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
