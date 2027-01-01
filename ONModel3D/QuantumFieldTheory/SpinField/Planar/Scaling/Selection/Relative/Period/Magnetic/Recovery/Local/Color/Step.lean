module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Color.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Center


/-! The raw response stays in the fixed color sector before any exterior quotient. Both the inserted slot and every occupied child are transported by the same action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color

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
open Local.Level (Rows)
open Mark.Orbit (push)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)

variable {p : A → (Fin k → A) → ℝ} (hp : Rows ρ p)
    (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2) (hu : u < 1/2)
    (L : Layout F u u k)
    {a : Spacing} (h : Margin F q v u s a) (hs : ∀ i, s ≤ (L.scale i).val)
    (V : Values n (Mass F q)) (Y : A → Mass F q)


variable {U : A → Mass F u} {D : Values n (A → Mass F u)} {V : Values n (Mass F q)}

omit [Fintype A] in
theorem leaf (hU : Coherent ρ U) (hD : ∀ j, Coherent ρ (D j)) (t : Fin k → A)
    (g : Signed (Fin 2)) (i : Fin k) (j : Index n) :
    push g (Level.leaf η hA hu L U D ((ρ (1,g)).symm ∘ t) i j) =
      Level.leaf η hA hu L U D t i j := by
  rw [Level.leaf,Level.leaf,Full.push_product]
  refine congrArg _ (funext fun l => ?_)
  by_cases hi : l = i
  · rw [hi,Function.update_self,Function.update_self]
    exact hD _ g _
  rw [Function.update_of_ne hi,Function.update_of_ne hi]
  exact hU g _

omit [Fintype A] in
theorem gap (hY : Coherent ρ Y) (hv : ∀ g, act g V = V) (t : Fin k → A)
    (g : Signed (Fin 2)) (j : Index n) :
    push g (Level.gap η hA hq L h hs V Y ((ρ (1,g)).symm ∘ t) j) =
      Level.gap η hA hq L h hs V Y t j := by
  change act g (Level.gap η hA hq L h hs V Y ((ρ (1,g)).symm ∘ t)) j = _
  rw [Level.gap,Level.gap,column_act g η hA hq _ (hv g)]
  have he (c : A) : act g (Power.pure (n := n) 1 (Y ((ρ (1,g)).symm c))) =
      Power.pure 1 (Y c) := by
    funext l
    rw [act,Power.pure,Power.pure,map_smul,hY g c]
  simp only [Function.comp_apply,he]

include hp in
theorem coherent (hY : Coherent ρ Y) (hU : Coherent ρ U)
    (hv : ∀ g, act g V = V) (hD : ∀ j, Coherent ρ (D j))
    (j : Index n) :
    Coherent ρ (Level.step η hA hq hu L h hs V Y p U D j) := by
  refine combine hp _ (fun g t => ?_)
  rw [map_add,map_sum,gap η hA hq L h hs Y hY hv]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => leaf η hA hu L hU hD t g i j)

theorem projected (hD : ∀ j, Coherent ρ (D j)) :
    Full.Center.average ρ D = D := by
  funext j
  rw [Full.Center.average_apply]
  exact (coherent_iff _).mp (hD j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color
end
