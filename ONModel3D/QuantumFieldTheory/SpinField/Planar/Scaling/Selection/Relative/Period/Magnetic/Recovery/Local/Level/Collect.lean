module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Center


/-! Marginalizing the direct response leaves the gap insertion and one occurrence of the full incoming sum at each child site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level

open Network Network.Flow Finset
open Flow.Slot (Mass)
open Placement (Layout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Restart.Symmetry (Group3 site)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {q u v s Δ σ : ℝ} {m k n : ℕ}
    {S : Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A}

open Report (vacuum)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)

variable {p : A → (Fin k → A) → ℝ} (hp : Rows ρ p)
    (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2) (hu : u < 1/2)
    (L : Layout F u u k)
    {a : Spacing} (h : Margin F q v u s a) (hs : ∀ i, s ≤ (L.scale i).val)
    (V : Values n (Mass F q)) (Y : A → Mass F q)

open Full.Center (sum_apply)

variable (U : A → Mass F u) (D : Values n (A → Mass F u))

theorem collect_leaf (hU : ∑ c, U c = vacuum F u η)
    (i : Fin k) (j : Index n) :
    ∑ t, leaf η hA hu L U D t i j =
      Total.child L hA hu i η (Full.Center.sum D) j := by
  let X := fun (l : Fin k) (c : A) => if l = i then D j c else U c
  have he (t : Fin k → A) : Function.update (U ∘ t) i (D j (t i)) =
      fun l => X l (t l) := by
    funext l
    by_cases hl : l = i <;> simp [hl,X]
  have hs : (fun l => ∑ c, X l c) = Function.update (fun _ => vacuum F u η) i (Full.Center.sum D j) := by
    funext l
    by_cases hl : l = i
    · simp only [hl,X,ite_true,Function.update_self,Full.Center.sum_apply,Finset.sum_apply,letter]
    simp [hl,X,hU]
  have hh := (L.product η hA hu).map_sum X
  simp_rw [leaf,he]
  rw [← hh,hs,Total.product_one]
  rfl

theorem collect_gap (hY : ∑ c, Y c = vacuum F q η) (j : Index n) :
    ∑ t, gap η hA hq L h hs V Y t j = Total.coreColumn L hA hq h hs η V j := by
  let H := (h.window L hs).window
  let f := (H.product η hA hq).curryLeft (V j)
  have he (t : Fin k → A) : gap η hA hq L h hs V Y t j = f (Y ∘ t) :=
    gap_eq η hA hq L h hs V Y t j
  simp_rw [he]
  rw [Total.coreColumn,Total.core_column η hA hq h V L hs]
  change _ = H.insert η hA hq _
  rw [← H.product_apply]
  change (∑ t : Fin k → A, f (fun i => Y (t i))) = f (fun _ => vacuum F q η)
  rw [← hY,ContinuousMultilinearMap.map_sum]

include hp in
theorem collect (hY : ∑ c, Y c = vacuum F q η) (hU : ∑ c, U c = vacuum F u η) :
    Full.Center.sum (step η hA hq hu L h hs V Y p U D) =
      Total.coreColumn L hA hq h hs η V +
        ∑ i, Total.child L hA hu i η (Full.Center.sum D) := by
  funext j
  rw [Full.Center.sum_apply,Finset.sum_apply]
  simp only [letter,step]
  rw [total hp,Finset.sum_add_distrib,Pi.add_apply,collect_gap η hA hq L h hs V Y hY j,sum_comm,Finset.sum_apply]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => collect_leaf η hA hu L U D hU i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
