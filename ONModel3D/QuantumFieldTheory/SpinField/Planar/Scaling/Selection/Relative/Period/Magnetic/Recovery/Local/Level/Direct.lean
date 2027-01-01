module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Track


/-! Write a single uncompressed response step on actual finite words. The incoming jet occupies exactly one child and the insertion occupies the complementary region. -/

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

variable (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2) (hu : u < 1/2)
    (L : Layout F u u k)
    {a : Spacing} (h : Margin F q v u s a) (hs : ∀ i, s ≤ (L.scale i).val)
    (V : Values n (Mass F q)) (Y : A → Mass F q)

variable (p : A → (Fin k → A) → ℝ) (U : A → Mass F u)
    (D : Values n (A → Mass F u))

def leaf (t : Fin k → A) (i : Fin k) : Values n (Mass F u) :=
  fun j => L.product η hA hu (Function.update (U ∘ t) i (D j (t i)))

def gap (t : Fin k → A) : Values n (Mass F u) :=
  (h.window L hs).window.column η hA hq V (fun l => Power.pure 1 (Y (t l)))

def direct : Values n (A → Mass F u) :=
  fun j c => ∑ t, p c t • ∑ i, leaf η hA hu L U D t i j

def step : Values n (A → Mass F u) :=
  fun j c => ∑ t, p c t •
    (gap η hA hq L h hs V Y t j + ∑ i, leaf η hA hu L U D t i j)

theorem leaf_eq (t : Fin k → A) (i : Fin k) :
    leaf η hA hu L U D t i =
      multiply n (L.product η hA hu) (Function.update
        (fun l => letter (Power.pure 1 U) (t l)) i (letter D (t i))) := by
  exact (one_slot (L.product η hA hu) i (U ∘ t) (letter D (t i))).symm

omit [Fintype A] in
theorem gap_eq (t : Fin k → A) (j : Index n) :
    gap η hA hq L h hs V Y t j =
      (h.window L hs).window.product η hA hq (Fin.cons (V j) (Y ∘ t)) := by
  unfold gap Window.column
  rw [← funext ((h.window L hs).window.product_apply η hA hq),front]
  rfl

theorem step_eq :
    step η hA hq hu L h hs V Y p U D =
      direct η hA hu L p U D + h.forcing η hA hq V (Power.pure 1 Y) L hs p := by
  funext j c
  rw [step,Pi.add_apply,Pi.add_apply,direct,Margin.forcing]
  conv_rhs => rw [add_comm]
  rw [← sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_add]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
