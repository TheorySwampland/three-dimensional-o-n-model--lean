module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Rebuild

/-! After deletion, cancel the exterior part and change both conditional laws to the smaller panel. -/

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
variable [Fintype X] {p : Law (Word X N)} {b : Site → X → A}
    {ε ρ : ℝ} {F G : Word X N → ℝ}
variable {q : Law (Word X n)} {c : Site → X → A} {y : X → B}
    {hw : StatisticalMechanics.move z (box n) ⊆ box N}
    {U V : Word X n → ℝ}

omit [Fintype X] in
theorem Moment.condition {I J : Type} [Fintype I] {w : Law I} {f g : I → ℝ}
    (h : Moment w k (P.err i) (fun x => f x - g x)) (hk : 0 < k) (u : I → J) :
    Moment w k (P.err i) (fun x => expect w u f x - expect w u g x) := by
  rw [← funext (expect_sub w u f g)]
  exact h.post hk u

theorem Aperture.shrink (h : Aperture P p q b c y hw k d r)
    (hu : ∀ x, |U x| ≤ P.H^12) (hU : ReadsOn (fun i : ↥(box n) => i.val ∈ box (2*r)) U)
    (hv : ∀ x, |V x| ≤ P.H^12) (hV : ReadsOn (fun i : ↥(box n) => i.val ∈ box (2*r)) V)
    (hf : ∀ x, |F x| ≤ P.H^12) (hF : Outside (6*r+32) F) :
    Moment p k (P.err (24*(d+1)+3)) (fun x =>
      expect p (terminal y) (Fibre.response p (chart b) d ((U ∘ crop hw) + F) (V ∘ crop hw)) x -
      expect q (terminal y) (Fibre.response q (subchart c (7*r)) d U V) (crop hw x)) := by
  have hc := Across.cancel h.across h.order h.price
    (fun x => hu (crop hw x)) (reads_crop hU hw h.center (by omega))
    hf (hF.edge le_rfl) (fun x => hv (crop hw x)) (reads_crop hV hw h.center (by omega))
  have hp := h.active_project hu hU hv hV
  have ht := (hc.chain hp h.order).condition h.order (terminal y)
  have he := h.final_project (response_cap P q (subchart c (7*r)) d hu hv)
    (subchart_reads q c (7*r) d U V)
  exact (ht.chain he h.order).relax (by omega)

def openingRadius (r : ℕ) (R : Flags d) :=
  if h : R.Nonempty then Ring.radius r (R.min' h).val else r

theorem openingRadius_bounds (hR : R.Nonempty) (r : ℕ) :
    r ≤ openingRadius r R ∧ openingRadius r R ≤ Ring.radius r d := by
  rw [openingRadius,dite_eq_left hR]
  exact ⟨Ring.radius_le _ _,Ring.radius_mono _ (Nat.lt_succ_iff.mp (R.min' hR).isLt)⟩

def reply (q : Law (Word X n)) (c : Site → X → A) (f : Word X s → ℝ)
    (r : ℕ) (Z V : Word X n → ℝ) (R : Flags d) :=
  Fibre.response q (subchart c (7*openingRadius r R)) d
    (maskedBulk f r R (box (openingRadius r R)) + Z) V

def reconstructed (q : Law (Word X n)) (c : Site → X → A) (f : Word X s → ℝ)
    (r d : ℕ) (Z V : Word X n → ℝ) :=
  rebuild (reply (d := d) q c f r Z V)

theorem reconstructed_bound {Z : Word X n → ℝ} (q : Law (Word X n)) (c : Site → X → A)
    (hu : Fibre.Budget P d) (ha : Within P a) (hr : Ring.radius r d ≤ a)
    (hf : ∀ x, |f x| ≤ P.H^9) (hz : ∀ x, |Z x| ≤ P.H^11) (hv : ∀ x, |V x| ≤ P.H^12) (x : Word X n) :
    |reconstructed q c f r d Z V x| ≤ P.H^(13*(d+1)+1) := by
  refine rebuild_bound hu (fun R hR => response_cap P q _ d ?_ hv) x
  have hj := (openingRadius_bounds (holes_nonempty hR) r).2.trans hr
  exact fun z => P.abs_add (maskedBulk_bound ha hf (r := r) (R := R) (box_subset hj) z) (hz z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
