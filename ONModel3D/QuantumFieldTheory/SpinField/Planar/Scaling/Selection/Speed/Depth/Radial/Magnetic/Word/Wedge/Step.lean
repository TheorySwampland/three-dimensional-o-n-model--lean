module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Color
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At any retained order the two real predictions use a common scalar mode. All other terms come from lower orders of the incoming pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset Real WordJet PowerSeries TreeJet
open WordJet.Refine (wedge)
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {k n j : ℕ} {r δ M K χ η : ℝ} {u v : Direction}
    {f g : I → Direction}

open Recovery.Letter.Restart.Symmetry (Group3)
variable {e : Group3 → Equiv.Perm I} {H : Fin 2 → J → ℝ} {F G : Fin 2 → I → Direction}

open Letter.Packet.Field.Annulus.Symmetry (halfTurn)

omit [Fintype I] in
theorem coefficient (hc : Expense.Colored e k F) (hn : n ≤ k) :
    Vector e (fun i z => coeff n (F i z)) := by
  intro a ha i z
  exact (hc a ha i z n hn).trans (coeff_C_mul ..)

omit [Fintype I] in
theorem signed (hc : Expense.Colored e k F) (hn : n ≤ k) (i : Fin 2) :
    Expense.Signed (F i) n (e halfTurn) :=
  fun z j hj => hc.odd i z j (hj.trans hn)

theorem step (hχ : 0 ≤ χ) (hc : Expense.Contracts Q T P (e halfTurn) χ)
    (hm : Mode Q T P e H η) (ho : ∀ o, 0 < Q.charge T o)
    (hr : 0 < r) (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hn : n ≤ k)
    (hf : Expense.Colored e k F) (hg : Expense.Colored e k G)
    (hM : 0 ≤ M) (hF : ∀ i z, testNorm n r (F i z) ≤ M)
    (hG : ∀ i z, testNorm n r (G i z) ≤ M) (i : Fin 2) :
    let E := (n+1:ℝ)*(η*M)
    area Q T n r (Q.predict T P k r δ (F i)) (Q.predict T P k r δ (G i)) ≤
      2*(E*(χ*M)+(χ*M+E)*E) + 10 * previous Q P n r (F i) (G i) := by
  obtain ⟨b,hb⟩ := hm.series hr hM hF (fun _ hd' => coefficient hf (hd'.trans hn))
  obtain ⟨c,hc'⟩ := hm.series hr hM hG (fun _ hd' => coefficient hg (hd'.trans hn))
  exact (transfer Q T P ho hd hu hn _ _).trans (add_le_add (collapse
    (plain_norm hχ hc ho (signed hf hn i) (hF i))
    (plain_norm hχ hc ho (signed hg hn i) (hG i)) (hb i) (hc' i)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
