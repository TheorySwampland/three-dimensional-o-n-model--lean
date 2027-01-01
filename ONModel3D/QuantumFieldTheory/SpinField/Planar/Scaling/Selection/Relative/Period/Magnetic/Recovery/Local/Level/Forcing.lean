module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Integral


/-! The full insertion commutes with replacement of all its ordinary children, after every normal test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level

open Network Network.Flow Finset Module MeasureTheory
open UniqueCFT.Rigidity.Arc (Jet)
open Flow.Slot (Mass)
open Placement (Layout)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {q u v s : ℝ} {n k : ℕ} {η : Wide}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    (p : Full.Chart η P R) (g : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)
    (hA : 1 ≤ F.protect) (hq : q < 1/2)
    {S : Set (Point 2)} {a : Spacing}
    (H : Window F q u k S a) (V : Values n (Mass F q))
    {U W : Fin k → Values n (Mass F q)}

include p g hr

theorem window (hu : ∀ i, U i - W i ∈ kernel P) :
    H.column η hA hq V U - H.column η hA hq V W ∈ kernel Q := by
  refine mem_kernel.mpr fun O ho => (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun l => ?_
  have he (y : S) : pair (Q O) (H.atPoint η hA hq V U y) =
      pair (Q O) (H.atPoint η hA hq V W y) := by
    rw [← sub_eq_zero,← pair_sub]
    apply mem_kernel.mp _ O ho
    refine replaceAll p g hr (H.layout y) hA hq ?_
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa only [Fin.cons_succ] using hu i
  rw [pair_sub,map_sub,sub_eq_zero,(Total.pairing g O (w := fun y =>
    (a.val^3)⁻¹ • H.atPoint η hA hq V U y) (H.average η hA hq V U) l).2,
    (Total.pairing g O (w := fun y =>
    (a.val^3)⁻¹ • H.atPoint η hA hq V W y) (H.average η hA hq V W) l).2]
  simp_rw [pair_smul,he]

variable [Fintype A] (h : Margin F q v u s a)
    (L : Layout F u u k) (hs : ∀ i, s ≤ (L.scale i).val)
    (r : A → (Fin k → A) → ℝ)
    {Y Z : Values n (A → Mass F q)}

theorem forcing (hy : Y - Z ∈ letterKernel P) :
    h.forcing η hA hq V Y L hs r - h.forcing η hA hq V Z L hs r ∈ letterKernel Q := by
  refine mem_letterKernel.mpr fun c => ?_
  let f (X : Values n (A → Mass F q)) (x : Fin k → A) :=
    (h.window L hs).window.column η hA hq V (fun i => letter X (x i))
  have he (X : Values n (A → Mass F q)) :
      letter (h.forcing η hA hq V X L hs r) c = ∑ x, r c x • f X x := by
    funext j
    simp only [letter,Margin.forcing,f,Finset.sum_apply,Pi.smul_apply]
  change letter (h.forcing η hA hq V Y L hs r) c - letter (h.forcing η hA hq V Z L hs r) c ∈ _
  rw [he,he,← Finset.sum_sub_distrib]
  refine (kernel Q).sum_mem (fun x _ => ?_)
  rw [← smul_sub]
  exact (kernel Q).smul_mem _ (window p g hr hA hq _ _ fun i => mem_letterKernel.mp hy (x i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
