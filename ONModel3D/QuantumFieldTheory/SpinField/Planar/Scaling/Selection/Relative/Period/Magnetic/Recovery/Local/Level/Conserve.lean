module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Replace
import Mathlib.Tactic.Abel

/-! The response sum agrees with the common background modulo every exterior test at the next depth. -/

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

variable {η : Wide} {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    (q₀ : Full.Chart η P R) (q₁ : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)
    (U : A → Mass F u) (D : Values n (A → Mass F u))

include q₁ hr in
theorem child_sub {X Y : Values n (Mass F u)}
    (hx : X - Y ∈ kernel Q) (i : Fin k) :
    Total.child L hA hu i η X - Total.child L hA hu i η Y ∈ kernel Q := by
  let B := Total.single L i
  have he (Z : Values n (Mass F u)) :
      Total.child L hA hu i η Z = multiply n (B.product η hA hu) (fun _ => Z) := by
    have hh : (fun _ : Fin 1 => Z) = Function.update
        (fun _ : Fin 1 => Power.pure 1 (0 : Mass F u)) 0 Z := by
      funext j
      rw [Subsingleton.elim j 0,Function.update_self]
    rw [hh,one_slot (B.product η hA hu) 0 (fun _ => 0)]
    refine funext fun j => congrArg (B.product η hA hu) (funext fun i => ?_)
    rw [Subsingleton.elim i 0,Function.update_self]
  rw [he,he]
  exact replaceAll q₁ q₁ hr B hA hu fun _ => hx

include q₀ q₁ hr hp in
theorem conserve (hf : Total.Fits L v) (hc : Seed.Clearance h.blank.window)
    (hv : Link.Resolves P η hA hq V)
    (hY : ∑ c, Y c = vacuum F q η) (hU : ∑ c, U c = vacuum F u η)
    (hd : Full.Center.sum D - h.total η hA hq V ∈ kernel Q) :
    Full.Center.sum (step η hA hq hu L h hs V Y p U D) - h.total η hA hq V ∈ kernel Q := by
  rw [collect hp η hA hq hu L h hs V Y U D hY hU]
  have h₁ := Total.balance L hA hq h hu q₀ q₁ hr hf hs hc hv
  have h₂ := (kernel Q).sum_mem (t := Finset.univ)
    (fun i _ => child_sub hA hu L q₁ hr hd i)
  rw [Finset.sum_sub_distrib] at h₂
  convert (kernel Q).add_mem h₁ h₂ using 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
