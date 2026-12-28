module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Band

/-! For local groups in the same outer cube, compare all roots at
the common outer radius. The microscopic alternative is used only on
singletons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed NonGaussian
open Induction (Diameter)
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {T : ℕ → ℝ} {M R m k l n : ℕ} {a W c H U B η D : ℝ}
  {x : I → LatticeBond} {r : I → ℝ} {A : Finset I} {z : I}

def localCost (k : ℕ) (B η a W c H U : ℝ) : ℝ :=
  max 1 (max (c*H) U * (W * mark 1 a (margin k B η)))

theorem localCost_one (k : ℕ) (B η a W c H U : ℝ) :
    1 ≤ localCost k B η a W c H U := le_max_left ..

omit [Fintype I] in
private theorem convert_cost (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (ha : 0 ≤ a) (hw : Control ν a W) (h : Band k B η D n)
    {α Y : ℝ} (hα : 0 ≤ α) (hU : α ≤ max (c*H) U) (j : ℕ)
    (hl : 0 < l) (hln : l ≤ n) (hf : margin k B η * n ≤ l)
    {t : Cumulant.Tree I} (ht : t.Fits A)
    (hy : Y ≤ α * t.product R a x A * price ν R l j) :
    Y ≤ (localCost k B η a W c H U)^A.card * t.product R a x A * price ν R n j := by
  have hp : 0 ≤ t.product R a x A := (Real.exp_pos _).le
  have hW := zero_le_one.trans hw.one
  have h₁ : α * (W * mark 1 a (margin k B η)) ≤ (localCost k B η a W c H U)^A.card :=
    Induction.small_cost ht (localCost_one ..)
      ((mul_le_mul_of_nonneg_right hU (mul_nonneg hW (Real.exp_pos _).le)).trans
        (le_max_right ..))
  refine hy.trans ((mul_le_mul_of_nonneg_left (hw.near hν ha hR hl hln h.margin_pos hf j)
    (mul_nonneg hα hp)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hp)
    (price_pos hν hR (hl.trans_le hln) j).le)
  exact le_of_eq (by ring)

theorem local_tree (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (ha : 0 ≤ a) (hc : 0 < c) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hw : Control ν a W) (h : Band k B η D n)
    (hl : Sharp ν T M R m k a H) (hu : Point ν T M R (m+1) U)
    (hd : Diameter x D) (hm : 0 < m) (hi : Fintype.card I = m+1)
    (hr : Near D m x r) (hA : A.card ≤ m) (hz : z ∈ A)
    (q : I → Prop) [DecidablePred q] (flag : Bool) (j : Fin 2) :
    let F := body ν T M R (m+1) x q flag j A z
    let l := radius B η x r A
    ∃ t : Cumulant.Tree I, t.Fits A ∧
      (k ≤ l → c * prediction F l ≤ (localCost k B η a W c H U)^A.card *
        t.product R a x A * price ν R n (legs q flag A)) ∧
      (l < k → ∀ σ, |F σ| ≤ (localCost k B η a W c H U)^A.card *
        t.product R a x A * price ν R n (legs q flag A)) := by
  dsimp only
  have hf := h.fraction (hd.half hm hi hr z)
  by_cases hs : k ≤ radius B η x r A
  · obtain ⟨t,ht,hp⟩ := hl x q flag j A hA z hz _ hs
      (fun _ h₁ _ h₂ => shell_large h.step h.far hs h₁ h₂)
    have hle : radius B η x r A ≤ n := by
      have h1 := (h.radius hd hr A).trans h.lower
      exact Nat.cast_le.mp (by linarith only [h1,Nat.cast_nonneg (α := ℝ) (radius B η x r A)] : (radius B η x r A : ℝ) ≤ n)
    refine ⟨t,ht,fun _ => ?_,fun hlt => (hlt.not_ge hs).elim⟩
    refine convert_cost hν hR ha hw h (mul_nonneg hc.le hH) (le_max_left _ U) _
      (h.step.trans_le hs) hle (hf.trans (scale_active h.step hs hz)) ht ?_
    rw [body,cluster_cut (hA.trans (Nat.le_succ _)) hA]
    exact (mul_le_mul_of_nonneg_left hp hc.le).trans_eq (by ring)
  · have hf' := hf.trans (scale_inactive h.step (lt_of_not_ge hs) hz)
    obtain rfl := shell_single h.step h.far (lt_of_not_ge hs) hz
    let t : Cumulant.Tree I := ⟨z,id,fun _ => 0⟩
    have ht : t.Fits {z} := by simp [Tree.Fits,t]
    refine ⟨t,ht,fun he => (hs he).elim,fun _ σ => ?_⟩
    have hn : 1 ≤ n := h.step.trans_le h.long
    refine convert_cost hν hR ha hw h hU (le_max_right (c*H) _) _ zero_lt_one hn
      (by rw [Nat.cast_one]; exact hf') ht ?_
    rw [show t.product R a x {z} = 1 by simp [Tree.product,Tree.link,t],mul_one]
    exact hu _ _ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
