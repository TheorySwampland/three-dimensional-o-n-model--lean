module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Translate

/-! Align the actual coarse tilt, including its retained exterior and an optional additional inner insertion. -/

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
variable {Z : Word X n → ℝ}

theorem Lens.zoom (h : Lens P p q b c y hw k d r)
    (hs : s ≤ r/4) (ha : Within P a) (hr : 9*Ring.radius r d ≤ a)
    (hf : ∀ x, |f x| ≤ P.H^9) (hz : ∀ x, |Z x| ≤ P.H^11)
    (hZ : ReadsOn (fun i : ↥(box n) => i.val ∈ box r) Z)
    (hv : ∀ x, |V x| ≤ P.H^12) (hV : ReadsOn (fun i : ↥(box n) => i.val ∈ box r) V)
    (hg : ∀ x, |G x| ≤ P.H^10) (hG : Outside (7*Ring.radius r d) G) :
    Moment p k (P.err (24*(d+1)+4)) (fun x =>
      expect p (terminal y) (Fibre.response p (chart b) d
        (bulk a f+G+(Z ∘ crop hw)) (V ∘ crop hw)) x -
      expect q (terminal y) (reconstructed q c f r d Z V) (crop hw x)) := by
  have h₀ := Ring.radius_le r d
  have hn := h.space
  obtain ⟨B,hB,hb,he⟩ := bulk_crop_exterior (l := 7*Ring.radius r d) (m := 8*Ring.radius r d)
    hw h.center (by omega) (by omega) (by omega) ha hf
  have hi : bulk a f+G+(Z ∘ crop hw) =
      (((bulk (8*Ring.radius r d) f+Z) ∘ crop hw)+(B+G)) := by
    rw [he,add_assoc _ B G,add_right_comm]
    rfl
  rw [hi]
  exact h.reduce (by omega) (ha.lower (by omega : 8*Ring.radius r d ≤ a)) (by omega)
    hf hz hZ hv hV (fun x => P.abs_add (hb x) (hg x)) (hB.add hG)

theorem Lens.unmarked (h : Lens P p q b c y hw k d r)
    (hs : s ≤ r/4) (ha : Within P a) (hr : 9*Ring.radius r d ≤ a)
    (hf : ∀ x, |f x| ≤ P.H^9) (hv : ∀ x, |V x| ≤ P.H^12)
    (hV : ReadsOn (fun i : ↥(box n) => i.val ∈ box r) V)
    (hg : ∀ x, |G x| ≤ P.H^10) (hG : Outside (7*Ring.radius r d) G) :
    Moment p k (P.err (24*(d+1)+4)) (fun x =>
      expect p (terminal y) (Fibre.response p (chart b) d (bulk a f+G) (V ∘ crop hw)) x -
      expect q (terminal y) (reconstructed q c f r d 0 V) (crop hw x)) := by
  have he := h.zoom hs ha hr hf (Z := 0) (fun _ => by rw [Pi.zero_apply,abs_zero]; exact (P.pow_pos _).le)
    (fun _ _ _ => rfl) hv hV hg hG
  simpa only [show (0 : Word X n → ℝ) ∘ crop hw = (0 : Word X N → ℝ) from rfl,
    add_zero] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
