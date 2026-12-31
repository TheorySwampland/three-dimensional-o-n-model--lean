module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Profile

/-! One insertion in the interior and the other in the exterior have small joint response, in either orientation. -/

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

theorem SplitProfile.compare (h : SplitProfile P r l d E) (hk : 0 < k)
    (hu : Fibre.Budget P d) (u : Word X N → A) (v : Word X N → B) (V Z : Word X N → ℝ)
    (he : ∀ {D : Word X N → ℝ}, Cleared P r l D →
      Moment p k (P.err i) (fun x =>
        Fibre.response p u d (D+Z) V x - Fibre.response p v d D V x)) :
    Moment p k (P.err (i+1)) (fun x =>
      Fibre.response p u d (E+Z) V x - Fibre.response p v d E V x) := by
  obtain ⟨W,hW,rfl,hs⟩ := h
  have hc := Fibre.compare (p := p) (S := univ) (n := d) u v V V
    (hW.add (Degree.const 1 Z)) hW (by simp) hk (P.err_nonneg i)
    (fun S _ hS => he (hs S hS))
  rw [card_univ,Fintype.card_fin] at hc
  exact hc.mono ((mul_le_mul_of_nonneg_right hu.recovery (P.err_nonneg _)).trans_eq (P.err_next _))

theorem SplitProfile.distant (h : SplitProfile P r l d E) (hk : 0 < k)
    (hu : Fibre.Budget P d) (hb : BarrierBand P p b k r)
    (hz : ∀ x, |Z x| ≤ P.H^11) (hv : ∀ x, |V x| ≤ P.H^12)
    (hV : (Outside l Z ∧ ReadsOn (fun i : ↥(box N) => i.val ∈ box r) V) ∨
      (ReadsOn (fun i : ↥(box N) => i.val ∈ box r) Z ∧ Outside l V)) :
    Moment p k (P.err (24*(d+1)+3)) (fun x =>
      Fibre.response p (chart b) d (E+Z) V x - Fibre.response p (chart b) d E V x) := by
  refine h.compare hk hu _ _ V Z ?_
  intro D hd
  obtain ⟨m,n,F,G,hr,hm,hn,hl,rfl,hf,hF,hg,hG⟩ := hd
  have hs : Across p (chart b) k P.E (fun i => i.val ∈ box m) (fun i => i.val ∉ domain n) :=
    BarrierBand.separate hb hk le_rfl (by omega : r ≤ n) hm hn
  rcases hV with ⟨hZ,hV⟩ | ⟨hZ,hV⟩
  · exact Across.drop hs hk hu hf hF hg (hG.edge le_rfl) hz (hZ.edge hl) hv
      (fun x y e => hV x y fun j hj => e j (box_subset hr hj))
  rw [add_comm F G]
  exact Across.drop (Across.symm hs) hk hu hg (hG.edge le_rfl) hf hF hz
    (fun x y e => hZ x y fun j hj => e j (box_subset hr hj)) hv (hV.edge hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
