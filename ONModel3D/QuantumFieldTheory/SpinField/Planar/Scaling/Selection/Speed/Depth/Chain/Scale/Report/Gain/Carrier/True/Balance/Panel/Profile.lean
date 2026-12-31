module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Rebuild

/-! Separate the energy into two bounded terms by opening any one of the deleted annuli. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}
variable {E F G U V Z : Word X N → ℝ}
    [Fintype X] {p : Law (Word X N)} {b : Site → X → A} {c : Site → X → B}

def Cleared (P : Precision) (r l : ℕ) (E : Word X N → ℝ) : Prop :=
  ∃ (m n : ℕ) (F G : Word X N → ℝ),
    r ≤ m ∧ 2*m+32 ≤ n ∧ n ≤ N ∧ n ≤ l ∧ E = F+G ∧
      (∀ x, |F x| ≤ P.H^11) ∧ ReadsOn (fun i : ↥(box N) => i.val ∈ box m) F ∧
      (∀ x, |G x| ≤ P.H^11) ∧ Outside n G

def SplitProfile (P : Precision) (r l d : ℕ) (E : Word X N → ℝ) : Prop :=
  ∃ F : Flags d → Word X N → ℝ, Degree 1 F ∧ F ∅ = E ∧
    ∀ S : Flags d, S.Nonempty → Cleared P r l (F S)

omit [Fintype X] in
theorem split_profile (hs : s ≤ r) (h₀ : 16 ≤ r) (ha : Within P a) (hr : Ring.radius r d ≤ a)
    (hn : 7*Ring.radius r d ≤ N) (hh : 7*Ring.radius r d ≤ l)
    (hf : ∀ x, |f x| ≤ P.H^9) (hg : ∀ x, |G x| ≤ P.H^10) (hG : Outside l G) :
    SplitProfile P r l d (bulk a f + G) := by
  refine ⟨_,(maskedBulk_degree f r N d (box a)).add (Degree.const 1 G),?_,?_⟩
  · simp only [Pi.add_apply,maskedBulk_empty]
  intro S hS
  obtain ⟨u,hu⟩ := hS
  let j := Ring.radius r u.val
  have hj : r ≤ j := Ring.radius_le _ _
  have hj' : j ≤ Ring.radius r d := Ring.radius_mono _ (Nat.lt_succ_iff.mp u.isLt)
  let H := (maskedBulk f r S (box a \ box j) : Word X N → ℝ)
  refine ⟨2*j,7*j,maskedBulk f r S (box j),H+G,by omega,by omega,by omega,by omega,?_,
    ?_,maskedBulk_inside f r S (by omega),?_,
    (maskedBulk_outside f hu (hs.trans hj)).add (hG.lower (by omega))⟩
  · rw [Pi.add_apply,maskedBulk_split f r S (hj'.trans hr),add_assoc]
  · exact fun x => (maskedBulk_bound ha hf (r := r) (R := S)
      (box_subset (hj'.trans hr)) x).trans (P.pow_mono (by decide))
  exact fun x => P.abs_add (maskedBulk_bound ha hf (r := r) (R := S)
    (V := box a \ box j) sdiff_subset x) (hg x)

theorem Across.drop {I : Type} {u : Word X N → I} {S T : ↥(box N) → Prop}
    (hs : Across p u k P.E S T) (hk : 0 < k) (hu : Fibre.Budget P d)
    (hf : ∀ x, |F x| ≤ P.H^11) (hF : ReadsOn S F)
    (hg : ∀ x, |G x| ≤ P.H^11) (hG : ReadsOn T G)
    (hz : ∀ x, |Z x| ≤ P.H^11) (hZ : ReadsOn T Z)
    (hv : ∀ x, |V x| ≤ P.H^12) (hV : ReadsOn S V) :
    Moment p k (P.err (24*(d+1)+2)) (fun x =>
      Fibre.response p u d (F+G+Z) V x - Fibre.response p u d (F+G) V x) := by
  have h₁ : ∀ x, |F x| ≤ P.H^12 := fun x => (hf x).trans (P.pow_mono (by decide))
  have h₂ := hs.cancel hk hu h₁ hF (fun x => (hg x).trans (P.pow_mono (by decide))) hG hv hV
  have h₃ : ReadsOn T (G+Z) := fun x y e => congrArg₂ (· + ·) (hG x y e) (hZ x y e)
  have h₄ := hs.cancel hk hu h₁ hF (fun x => P.abs_add (hg x) (hz x)) h₃ hv hV
  rw [add_assoc F G Z]
  exact (h₄.chain h₂.reverse hk).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
