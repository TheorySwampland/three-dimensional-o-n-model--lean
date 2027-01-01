module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Select
import Mathlib.Tactic.Ring

/-! Carry both marked components through the same conditional prediction, with the full action of signed color permutations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Critical hiding halfTurn
open Finset Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 site bits)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open scoped Classical

variable {A Ω I J : Type} [Fintype A] [Fintype Ω] [Fintype I] [Fintype J]
    {m j k : ℕ} {S : Finset Site} {β : Group3 →* Equiv.Perm A}
    {Q : Model Ω} {P : Kernel Ω I} {T : Kernel Ω J}
    {a : Group3 → Equiv.Perm Ω} {e : Group3 → Equiv.Perm I} {d : Group3 → Equiv.Perm J}

def Colored (e : Group3 → Equiv.Perm I) (k : ℕ) (f : Fin 2 → I → Direction) :=
  ∀ g : Group3, g.1 = 1 → ∀ i z,
    Same k (f (g.2.perm i) (e g z)) (C (g.2.sign i) * f i z)

omit [Fintype I] in
theorem Colored.odd {f : Fin 2 → I → Direction} (h : Colored e k f) (i : Fin 2) :
    Signed (f i) k (e halfTurn) := by
  intro z
  have he := h halfTurn rfl i z
  change Same k (f i (e halfTurn z)) (C (-1)*f i z) at he
  rwa [map_neg,map_one,neg_one_mul] at he

theorem Colored.step {f : Fin 2 → I → Direction} (h : Colored e k f)
    (hq : ∀ g : Group3, g.1 = 1 → Invariant Q k (a g))
    (ht : ∀ g : Group3, g.1 = 1 → Commutes T (a g) (d g))
    (hp : ∀ g : Group3, g.1 = 1 → Commutes P (a g) (e g)) (r δ : ℝ) :
    Colored d k (fun i => Q.predict T P k r δ (f i)) :=
  fun g hg i z => (hq g hg).transfer (ht g hg) (hp g hg) (h g hg i) _ _ z

def Marked (β : Group3 →* Equiv.Perm A) (f : Fin 2 → A → ℝ) :=
  ∀ g : Group3, g.1 = 1 → ∀ i z, f (g.2.perm i) (β g z) = g.2.sign i * f i z

omit [Fintype A] in
theorem Marked.tagged (β : Group3 →* Equiv.Perm A) (ζ : ℝ) :
    Marked (bits β) (fun i z => ζ * Tag.mark i z) := by
  intro g _ i z
  dsimp only
  have he := Recovery.Letter.Restart.Symmetry.mark (β g) g.2 i (bits β g z)
  change Tag.mark i ((bits β g).symm (bits β g z)) = _ at he
  rw [Equiv.symm_apply_apply] at he
  rw [he,mul_left_comm (g.2.sign i),← mul_assoc (g.2.sign i),← pow_two,g.2.sign_sq,one_mul]

omit [Fintype A] in
theorem Marked.source {f : Fin 2 → A → ℝ} (h : Marked β f) (k : ℕ) :
    Colored (fun g => β g) k (fun i z => C (f i z)) := by
  intro g hg i z
  dsimp only
  rw [h g hg i z,map_mul]
  exact fun _ _ => rfl

theorem point_action (a : Equiv.Perm A) (p : ↥S) :
    Commutes (pointKernel A p) (flip a ↥S) a := by
  intro w i
  simp [pointKernel,flip_apply]

open Meet.Restart.Layer (relabel)
open Meet.Erase (inputs rows)
variable {K : Channel (width m) A} {g : Group3}

theorem block_action (h : Respects β K) (hg : g.1 = 1) (S : Finset Site)
    (w : ↥(K.support S) → A) (z : ↥S → A) :
    (K.block S (β g ∘ w)).mass (β g ∘ z) = (K.block S w).mass z := by
  change (∏ i, (K.rule ((β g ∘ w) ∘ K.address i)).mass (β g (z i))) =
    ∏ i, (K.rule (w ∘ K.address i)).mass (z i)
  refine prod_congr rfl fun i _ => ?_
  let y : Site → A := fun x => if hx : x ∈ K.support S then w ⟨x,hx⟩ else z i
  have he : K.input y i.val = w ∘ K.address i := by
    funext a
    exact dite_eq_left (K.address i a).property
  have hu := h g⁻¹ y i.val (z i)
  rw [Prod.fst_inv,hg,inv_one,map_one,map_inv] at hu
  change (K.rule (β g ∘ K.input y i.val)).mass (β g (z i)) =
    (K.rule (K.input y i.val)).mass (z i) at hu
  rw [he] at hu
  exact hu

theorem row_action (h : Respects β K) (hg : g.1 = 1) (S : Finset Site)
    (n : ℕ) (w : ↥(inputs K S n) → A) (z : ↥S → A) :
    (rows K S n (β g ∘ w)).mass (β g ∘ z) = (rows K S n w).mass z := by
  induction n with
  | zero => exact block_action h hg _ _ _
  | succ n ih =>
    change (∑ y, (K.block (inputs K S n) (β g ∘ w)).mass y *
      (rows K S n y).mass (β g ∘ z)) =
      ∑ y, (K.block (inputs K S n) w).mass y * (rows K S n y).mass z
    symm
    refine Fintype.sum_equiv (flip (β g) ↥(inputs K S n)) _ _ fun y => ?_
    exact (congrArg₂ (· * ·) (block_action h hg (inputs K S n) w y) (ih y)).symm

theorem sample_action (h : Respects β K) (hg : g.1 = 1) {t : Entry.Ring}
    (ht : Entry.support K t ⊆ S) :
    Commutes (Entry.sample K t ht) (flip (β g) ↥S) (flip (β g) ↥t.2) :=
  fun w y => row_action h hg t.2 t.1 (Meet.Reading.project ht w) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
