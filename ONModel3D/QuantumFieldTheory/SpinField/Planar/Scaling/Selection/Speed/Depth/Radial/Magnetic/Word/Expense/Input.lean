module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Internal

/-! The initial marker can be a displaced bottom letter or any local reading of the first parent. Both use the same parity, shell budget and final coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Critical hiding halfTurn
open Finset Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Survey (thickness extentBox)
open Layout (smallBox budget outer)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m j d b t r L k : ℕ} {K : Channel (width m) A} {p : Site}
    {β : Group3 →* Equiv.Perm A} {e : Group3 → Equiv.Perm I}
    {ν : State} {M N Z γ δ η : ℝ}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "R" => Layout.report m j d p
abbrev StateSpace (A : Type) (m j : ℕ) := (↥(box (extentBox m j)) → A)
local notation "W" => StateSpace A m j
local notation "Outside" => (Layout.outer m j d p : Set Site)ᶜ
variable {P : Kernel W I} {V : Kernel W J} {Q : Model W}
    {f : Fin 2 → I → Direction} {hc : Meet.Mixing.Interior K}

abbrev Report (A : Type) (m j d : ℕ) (p : Site) :=
  Entry.Output A (Layout.report m j d p)

def action (β : Group3 →* Equiv.Perm A) (U : Finset Site) (g : Group3) :=
  flip (β g) ↥U

def Position.read (h : Position m j d p) (hc : Meet.Mixing.Interior K) :
    Kernel W (Report A m j d p) :=
  Entry.sample K R (h.within hc)

theorem Position.charge [Nonempty A] (h : Position m j d p) (hc : Meet.Mixing.Interior K)
    (Q : Model W) (o : Report A m j d p) : 0 < Q.charge (h.read hc) o :=
  sum_pos (fun x _ => mul_pos (Q.positive x) (UniqueCFT.Report.Law.positive _ o)) univ_nonempty

structure Input (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A) (j : ℕ)
    (p : Site) (P : Kernel (↥(box (Survey.extentBox m j)) → A) I)
    (e : Group3 → Equiv.Perm I) : Prop where
  action : ∀ g : Group3, g.1 = 1 → Commutes P (Expense.action β (box (Survey.extentBox m j)) g) (e g)
  opening : ∀ {d : ℕ} (h : Position m j d p),
    ∀ {J : Type} [Fintype J] {V : Kernel (↥(box (Survey.extentBox m j)) → A) J},
    V.Uses (outer m j d p : Set Site)ᶜ →
      Opening K (budget m 1) j (Layout.depth m j d) (Layout.reach m j d)
        (Layout.origin m j d p) (h.within hc) P V

variable [Nonempty A]

theorem Input.point (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    {y : ↥(box (extentBox m j))} (hy : ‖y.val-p‖ ≤ 4*(width m:ℝ)) :
    Input hc β j p (pointKernel A y) (fun g => β g) :=
  by
    refine ⟨fun _ _ => point_action _ _,?_⟩
    intro d h J _ V hv
    exact h.initial hc (h.offset hy) hv

theorem Input.local_report (hc : Meet.Mixing.Interior K) (hK : Respects β K)
    {a : Entry.Ring} (h : Entry.Single K j (Entry.cost 1 j) S
      {z | ‖z-p‖ ≤ 4*(width m:ℝ)} a) :
    Input hc β j p (Entry.sample K a h.within) (Expense.action β a.2) :=
  by
    refine ⟨fun _ hg => sample_action hK hg _,?_⟩
    intro d u J _ V hv
    exact u.following hc (h.mono (fun _ ha => u.offset ha) le_rfl).bundle hv

omit [Nonempty A] in
theorem invariant_table {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s : ℕ} (x : X) {a : Equiv.Perm A} {T : Finset Site}
    (h : Baseline U s (-(j:ℤ))) (hr : ∀ i ≤ k, reverses a U s j i T x) :
    Invariant (table h T x) k (flip a ↥T) := by
  intro y i hi
  simp only [table,Profile.ray,coeff_mk]
  exact hr i hi y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
