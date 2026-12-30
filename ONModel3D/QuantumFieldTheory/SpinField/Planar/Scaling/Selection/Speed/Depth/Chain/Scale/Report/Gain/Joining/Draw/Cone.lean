module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Influence

/-! A backwards dependency path may spend at most one
conditioning radius per rank. The same bound handles queries
about the local fee and about a fine slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}

abbrev Base (V E C : Type) (s R : ℕ) :=
  Word V (8*R) × E × (Task s R → Option (Set C))

def Cone (r : Sequence s R n) (H l : ℕ) (f : Task s R → ℕ) (i : Site) (d : ℕ)
    (j : Fin n) : Prop :=
  (r.task j).2.val ∈ Trace.window (d+(H-f (r.task j))*l) i

variable {b : Base V E C s R → Base V E C s R → Prop}

structure Guard (r : Sequence s R n) (W : Tape Ω Θ U V C E s m R) (i : Site) (a : ℕ)
    (b : Base V E C s R → Base V E C s R → Prop) : Prop where
  top : ∀ x z, b (W.top x,r.fixed W x) (W.top z,r.fixed W z) →
    ∀ k : Cell R, k.val ∈ Trace.window a i → W.top x k = W.top z k
  shared : ∀ x z, b (W.top x,r.fixed W x) (W.top z,r.fixed W z) →
    ∀ e : Task s R, r.shared e → e.2.val ∈ Trace.window a i → W.value e x = W.value e z

namespace Schedule

variable (h : Schedule W p l t H f r) (hg : Guard r W i a b) (hd : d+H*l+l ≤ a)

local notation "P" => r.process W p l t
local notation "D" => Cone r H l f i d

private theorem common {k : ℕ} (hg : Guard r W i a b) (hd : d+H*l+l ≤ a)
    (hx : (P).Agrees b (D) k x z) (he : r.doneAt k e)
    (hw : e.2.val ∈ Trace.window (d+(H-f e)*l) i) : W.value e x = W.value e z := by
  rcases (r.done_iff _ _).mp he with h₀|⟨j,rfl,hj⟩
  · have ht := Nat.mul_le_mul_right l (Nat.sub_le H (f e))
    exact hg.shared _ _ hx.1 e h₀ (wider hw (by omega))
  exact hx.2 j hj hw

include h hg hd

theorem closed : (P).Closed b (D) := by
  intro j hj x z he
  let e := r.task j
  change e.2.val ∈ Trace.window (d+(H-f e)*l) i at hj
  refine Tape.key_eq.mpr fun k hk => Tape.known_iff.mpr ⟨?_,?_⟩
  · have ht := Nat.mul_le_mul_right l (Nat.sub_le H (f e))
    exact hg.top _ _ he.1 k (between hk hj (by omega))
  intro u hu
  have hi := h.before e (u,k) hk hu
  have ht := h.room hi
  exact common hg hd he ((h.compatible j (u,k) hk).mpr hu) (between hk hj (by omega))

theorem reads (hc : W.Complete) {A : Type} {g : Ω → A}
    (hy : ∀ x z, b (W.top x,r.fixed W x) (W.top z,r.fixed W z) →
      (∀ k : Cell R, k.val ∈ Trace.window d i → W.cell k x = W.cell k z) → g x = g z) :
    (P).Reads b g := by
  refine ⟨D,h.closed hg hd,?_⟩
  intro x z he
  apply hy x z he.1
  intro k hk
  refine hc.recover _ _ (hg.top _ _ he.1 k (wider hk (by omega))) ?_
  intro u
  exact common (e := (u,k)) hg hd he (fun j _ => j.isLt)
    (wider hk (Nat.le_add_right _ _))

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
