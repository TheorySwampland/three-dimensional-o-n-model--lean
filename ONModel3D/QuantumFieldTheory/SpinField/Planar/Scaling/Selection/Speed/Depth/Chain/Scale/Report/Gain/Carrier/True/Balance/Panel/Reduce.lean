module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Shrink

/-! Reconstruct the response through one common panel. The translation is confined to the crop and to the active reporting mask. -/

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
    {U Z V : Word X n → ℝ}

structure Lens (P : Precision) (p : Law (Word X N)) (q : Law (Word X n))
    (b c : Site → X → A) (y : X → B) (hw : StatisticalMechanics.move z (box n) ⊆ box N)
    (k d r : ℕ) : Prop where
  large : 64 ≤ r
  space : 20*Ring.radius r d ≤ n
  cover : n ≤ N
  center : z ∈ box (r/4)
  order : 0 < k
  price : Fibre.Budget P d
  marginal : Image p q (crop hw)
  agree : ViewMatch b c z n
  active : BarrierBand P p b (2^d*k) r
  final : BarrierBand P p (fun _ => y) k r

theorem Lens.opening (h : Lens P p q b c y hw k d r) (hR : R.Nonempty) :
    Aperture P p q b c y hw k d (openingRadius r R) := by
  obtain ⟨hr,hm⟩ := openingRadius_bounds hR r
  exact ⟨h.large.trans hr,(Nat.mul_le_mul_left 20 hm).trans h.space,h.cover,
    box_subset (Nat.div_le_div_right hr) h.center,h.order,h.price,h.marginal,h.agree,
    fun hi => h.active (hr.trans hi),fun hi => h.final (hr.trans hi)⟩

theorem Lens.hole (h : Lens P p q b c y hw k d r) (hR : R.Nonempty)
    (hs : s ≤ r) (ha : Within P a) (hr : Ring.radius r d ≤ a)
    (hf : ∀ x, |f x| ≤ P.H^9) (hz : ∀ x, |Z x| ≤ P.H^11)
    (hZ : ReadsOn (fun i : ↥(box n) => i.val ∈ box r) Z)
    (hv : ∀ x, |V x| ≤ P.H^12)
    (hV : ReadsOn (fun i : ↥(box n) => i.val ∈ box r) V)
    (hg : ∀ x, |G x| ≤ P.H^11) (hG : Outside (7*Ring.radius r d) G) :
    Moment p k (P.err (24*(d+1)+3)) (fun x =>
      expect p (terminal y) (Fibre.response p (chart b) d
        (((maskedBulk f r R (box a)+Z) ∘ crop hw)+G) (V ∘ crop hw)) x -
      expect q (terminal y) (reply q c f r Z V R) (crop hw x)) := by
  let j := openingRadius r R
  have h₀ := h.large
  have hj : r ≤ j := (openingRadius_bounds hR r).1
  have hj' : j ≤ Ring.radius r d := (openingRadius_bounds hR r).2
  let W := (maskedBulk f r R (box a \ box j) : Word X n → ℝ)
  let U := (maskedBulk f r R (box j) : Word X n → ℝ)
  have hW : Outside (7*j) W := by
    unfold W j
    rw [openingRadius,dite_eq_left hR]
    exact maskedBulk_outside f (R.min'_mem hR) (hs.trans (Ring.radius_le ..))
  have ho : Outside (6*j+32) ((W ∘ crop hw)+G) :=
    (hW.crop hw h.center (by omega)).add (hG.lower (by omega))
  have he : ((maskedBulk f r R (box a)+Z) ∘ crop hw)+G =
      ((U+Z) ∘ crop hw)+((W ∘ crop hw)+G) := by
    rw [maskedBulk_split f r R (hj'.trans hr) (N := n),← add_assoc]
    funext x
    simp only [Function.comp_apply,Pi.add_apply, U,W]
    rw [add_right_comm _ _ (Z _)]
  rw [he]
  have hr' : r ≤ 2*j := by omega
  have hU : ReadsOn (fun i : ↥(box n) => i.val ∈ box (2*j)) U :=
    maskedBulk_inside f r R (by omega)
  refine (h.opening hR).shrink ?_ (fun x y e => congrArg₂ (· + ·) (hU x y e)
    (hZ x y fun l hl => e l (box_subset hr' hl))) hv
    (fun x y e => hV x y fun l hl => e l (box_subset hr' hl)) ?_ ho
  · exact fun x => P.abs_add (maskedBulk_bound ha hf (r := r) (R := R)
      (box_subset (hj'.trans hr)) x) (hz x)
  exact fun x => P.abs_add (maskedBulk_bound ha hf (r := r) (R := R)
    (V := box a \ box j) sdiff_subset (crop hw x)) (hg x)

theorem Lens.reduce (h : Lens P p q b c y hw k d r)
    (hs : s ≤ r) (ha : Within P a) (hr : Ring.radius r d ≤ a)
    (hf : ∀ x, |f x| ≤ P.H^9) (hz : ∀ x, |Z x| ≤ P.H^11)
    (hZ : ReadsOn (fun i : ↥(box n) => i.val ∈ box r) Z)
    (hv : ∀ x, |V x| ≤ P.H^12)
    (hV : ReadsOn (fun i : ↥(box n) => i.val ∈ box r) V)
    (hg : ∀ x, |G x| ≤ P.H^11) (hG : Outside (7*Ring.radius r d) G) :
    Moment p k (P.err (24*(d+1)+4)) (fun x =>
      expect p (terminal y) (Fibre.response p (chart b) d (((bulk a f+Z) ∘ crop hw)+G)
        (V ∘ crop hw)) x -
      expect q (terminal y) (reconstructed q c f r d Z V) (crop hw x)) := by
  have he := ((maskedBulk_degree f r n d (box a)).add (Degree.const 1 Z)).map
    (fun W => W ∘ (crop hw : Word X N → Word X n)) (fun _ _ => rfl)
  have hd := (Fibre.response_degree p (chart b) (he.add (Degree.const 1 G)) (V ∘ crop hw) d).map
    (expect p (terminal y)) (fun Z W => funext (expect_add p _ Z W))
  have hh := Moment.rebuild (p := p) (G := fun S => expect q (terminal y) (reply q c f r Z V S))
    (crop hw) h.price h.order hd (fun S hS =>
      h.hole (holes_nonempty hS) hs ha hr hf hz hZ hv hV hg hG)
  rw [reconstructed,rebuild_expect,← maskedBulk_empty f r a n d]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
