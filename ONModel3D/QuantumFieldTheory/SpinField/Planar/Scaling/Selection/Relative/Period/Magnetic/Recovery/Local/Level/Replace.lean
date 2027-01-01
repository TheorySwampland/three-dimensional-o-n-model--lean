module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Background


/-! Replace every slot of a finite word modulo the exterior kernel, including a distinguished derivative slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level

open Network Network.Flow Finset Module
open UniqueCFT.Rigidity.Arc (Jet)
open Flow.Slot (Mass)
open Placement (Layout)
open Initial.Place (Invariant)
open scoped Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {q u : ℝ} {n k : ℕ} {η : Wide}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    (h : Full.Chart η P R) (g : Full.Chart η Q R) (hr : Invariant F R)
    (L : Layout F q u k) (hA : 1 ≤ F.protect) (hq : q < 1/2)

include h g hr

theorem replaceAll {U V : Fin k → Values n (Mass F q)} (hu : ∀ i, U i - V i ∈ kernel P) :
    multiply n (L.product η hA hq) U - multiply n (L.product η hA hq) V ∈ kernel Q := by
  let W (s : Finset (Fin k)) j := if j ∈ s then U j else V j
  have he (s : Finset (Fin k)) :
      multiply n (L.product η hA hq) (W s) - multiply n (L.product η hA hq) V ∈ kernel Q := by
    induction s using Finset.induction_on with
    | empty => simp [W]
    | @insert i s hi ih =>
      have hh : multiply n (L.product η hA hq) (W (insert i s)) -
          multiply n (L.product η hA hq) (W s) ∈ kernel Q := by
        refine Full.insert h g hr L hA hq i (fun j hj => ?_) ?_
        · simp [W,hj]
        simpa [W,hi] using hu i
      simpa only [sub_add_sub_cancel] using (kernel Q).add_mem hh ih
  simpa [W] using he Finset.univ

variable [Fintype A] {U V D E : Values n (A → Mass F q)}

theorem word (hu : U - V ∈ letterKernel P) (x : Fin k → A) :
    multiply n (L.product η hA hq) (fun i => letter U (x i)) -
      multiply n (L.product η hA hq) (fun i => letter V (x i)) ∈ kernel Q :=
  replaceAll h g hr L hA hq fun i => mem_letterKernel.mp hu (x i)

theorem slot (hu : U - V ∈ letterKernel P) (hd : D - E ∈ letterKernel P)
    (x : Fin k → A) (i : Fin k) :
    multiply n (L.product η hA hq) (Function.update (fun j => letter U (x j)) i (letter D (x i))) -
      multiply n (L.product η hA hq) (Function.update (fun j => letter V (x j)) i (letter E (x i)))
      ∈ kernel Q := by
  refine replaceAll h g hr L hA hq fun j => ?_
  by_cases hj : j = i
  · rw [hj,Function.update_self,Function.update_self]
    exact mem_letterKernel.mp hd _
  rw [Function.update_of_ne hj,Function.update_of_ne hj]
  exact mem_letterKernel.mp hu _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
