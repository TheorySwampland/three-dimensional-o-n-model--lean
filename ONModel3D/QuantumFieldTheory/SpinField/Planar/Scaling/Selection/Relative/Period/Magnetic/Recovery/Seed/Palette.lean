module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Harvest

/-! Private likelihoods and coupled insertion weights respect simultaneous permutations of every input and output letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {hA : 1 ≤ F.protect} {hq : q < 1/2} {U : Values n (J → Mass F q)}
    {e : ℝ} {f g : (Site → J) → Jet ℂ n} {x y : Values n (Mass F u)}
    {C : Layout F q u X.card}

open Recovery.Local (Window Margin)
open Recovery.Local.Grid (selected mem_selected)
open Flow.Slot (scale Room)
open Filter
variable {Q : Probes n F q} {γ : ℝ} {r : Room F q η γ}
    {H : (↥D → J) → Jet ℂ n} {p : ℕ}

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
  (Signed Group3)
open Mark.Orbit (push)
variable {ρ : Group3 →* Equiv.Perm J} {α : Equiv.Perm J}
    (hk : ∀ (c : J) (w : Child m l → J), probability K (α c) (α ∘ w) = probability K c w)
    (hh : ∀ z, H (α ∘ z) = H z)

include hk in
theorem chance_relabel (z : Leaf m l d → J) (c : J) :
    chance K d (α ∘ z) (α c) = chance K d z c := by
  induction d generalizing c with
  | zero => simp [chance]
  | succ d ih =>
    rw [chance,chance]
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) α) _ _ fun w => ?_
    change _ = probability K (α c) (α ∘ w) *
      ∏ i, chance K d (α ∘ fun t => z (Fin.cons i t)) (α (w i))
    rw [hk]
    exact congrArg (_ * ·) (prod_congr rfl fun _ _ => (ih _ _).symm)

include hk hh in
theorem joint_relabel (i : Site) (c : J) (z : ↥(footprint m l d D i) → J) :
    jointWord K l d H i (α c) (α ∘ z) = jointWord K l d H i c z := by
  unfold jointWord
  refine congrArg₂ (· * ·) (hh _) (congrArg _ (chance_relabel hk _ c))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
