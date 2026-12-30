module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Moving

/-! A moving linear observation of a bounded line only sees its stationary coefficients. This permits inversion without interchanging a formal coefficient and an infinite sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ
open IsLocalRing BoundedContinuousFunction Filter
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_tail)
open scoped Topology

namespace Grid

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → MvPowerSeries ι ℝ) (M : ℕ) {f g : (ι → ℝ) → ℝ}

theorem congr (he : f =ᶠ[𝓝 0] g) : sample F M f = sample F M g := by
  rw [sample,sample,Germ.congr he]

theorem add (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    sample F M (fun z => f z + g z) = sample F M f + sample F M g := by
  rw [sample,formal_add hf hg,map_add,map_add]
  rfl

theorem sub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    sample F M (fun z => f z - g z) = sample F M f - sample F M g := by
  rw [sample,formal_sub hf hg,map_sub,map_sub]
  rfl

theorem sum {A : Type} {v : A → (ι → ℝ) → ℝ} (s : Finset A)
    (hv : ∀ i, AnalyticAt ℝ (v i) 0) :
    sample F M (fun z => ∑ i ∈ s, v i z) = ∑ i ∈ s, sample F M (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,sample_const,zero_smul]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [add F M (hv i) (Finset.analyticAt_fun_sum _ fun j _ => hv j),ih]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {x y : (ι → ℝ) → X} {L : (ι → ℝ) → X →L[ℝ] ℝ}

set_option maxHeartbeats 700000 in
theorem test {A : Type} {c : A → X →L[ℝ] ℝ} (hc : ∀ w, (∀ i, c i w = 0) → w = 0)
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0)
    (he : ∀ i, sample F M (c i ∘ x) = sample F M (c i ∘ y)) (hL : AnalyticAt ℝ L 0) :
    sample F M (fun z => L z (x z)) = sample F M (fun z => L z (y z)) := by
  let φ := (Separated.project F M).comp (read F M)
  have hφ : maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom := by
    intro p hp
    have ht : read F M p = 0 := read_tail F M hp
    change Separated.project F M (read F M p) = 0
    rw [ht,map_zero]
  let u := fun z => x z - y z
  have ht (i) : φ (formal (c i ∘ u)) = 0 := by
    change sample F M (fun z => c i (x z - y z)) = 0
    simp only [map_sub]
    exact (sub F M (((c i).analyticAt _).comp hx)
      (((c i).analyticAt _).comp hy)).trans (sub_eq_zero.mpr (he i))
  have hm := moving (R := Separated.Quotient F M) (N := M) (φ := φ)
    (g := fun _ : Unit => u) (v := fun _ : Unit => (1 : Separated.Quotient F M)) hc hφ
    (fun _ => hx.sub hy) (fun i => by
      simp only [Fintype.sum_unique]
      exact (mul_one (φ (formal (c i ∘ u)))).trans (ht i)) hL
  simp only [Fintype.sum_unique] at hm
  have hs : sample F M (fun z => L z (x z - y z)) = 0 :=
    (mul_one (φ (formal (fun z => L z (u z))))).symm.trans hm
  simp only [map_sub] at hs
  exact sub_eq_zero.mp ((sub F M (analytic_apply hL hx) (analytic_apply hL hy)).symm.trans hs)

variable {κ : Type} [Fintype κ]

theorem observe {x y : (ι → ℝ) → Line (κ → ℝ)} {L : (ι → ℝ) → Line (κ → ℝ) →L[ℝ] ℝ}
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0) (he : rows F M x = rows F M y)
    (hL : AnalyticAt ℝ L 0) :
    sample F M (fun z => L z (x z)) = sample F M (fun z => L z (y z)) := by
  let c := fun i : ℤ × κ => (ContinuousLinearMap.proj i.2 : (κ → ℝ) →L[ℝ] ℝ).comp
    (evalCLM ℝ i.1)
  apply test F M (c := c) _ hx hy _ hL
  · exact fun w hw => BoundedContinuousFunction.ext fun n => funext fun i => hw (n,i)
  · exact fun i => congrFun (congrFun he i.1) i.2

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
