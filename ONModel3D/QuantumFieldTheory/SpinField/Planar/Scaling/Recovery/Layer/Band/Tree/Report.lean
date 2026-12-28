module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Adjoint

/-! Verifying the adjoint on the actual report matrix. The input
can be an arbitrary integrable function on the full letter array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory Filter
open UniqueCFT.Report (Law)
open Letter (Word)
open scoped Function

variable {H A : Type} [Fintype H] [Fintype A] [MeasurableSpace H]
    [MeasurableSingletonClass H] [MeasurableSpace A]
    {r N : ℕ} {K : Site → Word H r → Law A}
    {q : Measure (Site → H)} {p : Measure (Site → A)}
    {F : (Site → H) → ℝ} {G : (Site → A) → ℝ}

def report (K : Site → Word H r → Law A) (N : ℕ) (x : Site → H) : Law (Word A N) :=
  Law.array fun i => K i.val (letters x i.val)

omit [MeasurableSpace A] in
theorem integral_report (hf : Integrable F q) (v : Word A N) :
    (∫ x, F x * (report K N x).mass v ∂q) =
      ∑ w, (∫ x in {x | window (box (combine N r)) x = w}, F x ∂q) *
        (transition K w).mass v := by
  let S (w : Word H (combine N r)) := {x | window (box (combine N r)) x = w}
  have hs (w) : MeasurableSet (S w) := measurable_window _ (measurableSet_singleton w)
  have hd : Pairwise (Disjoint on S) := fun _ _ h =>
    Set.disjoint_left.mpr fun x hx hy => h ((show window _ x = _ from hx).symm.trans hy)
  have he : (⋃ w, S w) = Set.univ :=
    Set.eq_univ_of_forall fun _ => Set.mem_iUnion.mpr ⟨_,rfl⟩
  have hi (w) : Set.EqOn (fun x => F x * (transition K w).mass v)
      (fun x => F x * (report K N x).mass v) (S w) := by
    intro x hx
    exact congrArg (fun u => F x * (transition K u).mass v)
      (show window (box (combine N r)) x = w from hx).symm
  have h := integral_iUnion_fintype hs hd fun w =>
    (hf.mul_const _).integrableOn.congr_fun (hi w) (hs w)
  rw [he,setIntegral_univ] at h
  refine h.trans (Finset.sum_congr rfl fun w _ => ?_)
  exact (setIntegral_congr_fun (hs w) (hi w).symm).trans (integral_mul_const _ _)

theorem Adjoint.of_report (hf : Integrable F q)
    (h : ∀ᶠ N in atTop, ∀ v : Word A N,
      (∫ z in {z | window (box N) z = v}, G z ∂p) =
        ∫ x, F x * (report K N x).mass v ∂q) : Adjoint K q p F G :=
  h.mono fun _ hv v => (hv v).trans (integral_report hf v)

theorem Output.of_report [IsProbabilityMeasure q]
    (h : ∀ᶠ N in atTop, ∀ v : Word A N, p.real {z | window (box N) z = v} =
      ∫ x, (report K N x).mass v ∂q) : Output K q p := by
  rw [output_iff]
  apply Adjoint.of_report (integrable_const (1 : ℝ))
  filter_upwards [h] with N hN v
  change (∫ _ in {z | window (box N) z = v}, (1 : ℝ) ∂p) =
    ∫ x, (1 : ℝ) * (report K N x).mass v ∂q
  simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul] using hN v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
