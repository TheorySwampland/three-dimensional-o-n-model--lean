module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Frond

/-! Recursive probabilities on the finite site set are precisely the private product likelihoods. -/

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

theorem chance_total (hk : ∀ a : Child m l → J, ∑ c, probability K c a = 1)
    (z : Leaf m l d → J) :
    ∑ c, chance K d z c = 1 := by
  induction d with
  | zero => simp [chance]
  | succ d ih =>
    simp only [chance]
    rw [sum_comm]
    simp_rw [← sum_mul,hk,one_mul]
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => ih _

def privateLaw (K : Reference.Channel (width m) J) (l : ℝ) (d : ℕ)
    (z : ↥(crown m l d) → J) (c : J) :=
  chance K d (z ∘ tipSite) c

theorem private_step (z : ↥(crown m l (d+1)) → J) (c : J) :
    privateLaw K l (d+1) z c =
      ∑ a : Child m l → J, probability K c a *
        ∏ i, privateLaw K l d (shiftedWord (parent_shift m l d) z i) (a i) := by
  rw [privateLaw,chance]
  refine sum_congr rfl fun a _ => congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  refine congrArg (fun w => chance K (l := l) d w (a i)) ?_
  funext p
  exact congrArg z (Subtype.ext (arrive_step i p))

theorem private_total (hk : ∀ a : Child m l → J, ∑ c, probability K c a = 1)
    (z : ↥(crown m l d) → J) :
    ∑ c, privateLaw K l d z c = 1 :=
  chance_total hk _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
