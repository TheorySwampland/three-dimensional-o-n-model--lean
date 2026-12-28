module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Exposure
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! Weakening any part of a free box preserves the upper bound by
the translated infinite-volume word. In particular the one remote mark
retains the same axial price as in the full lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Bridge Bridge.Arm
open Dipole (corr)
open Jump (tile tile_subset)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Arrival (place place_eq)
open NonGaussian.Qualification (amplitude)

variable {β : Band} {N : ℕ} {ρ C : ℝ}

theorem free_shift (β : Band) (o : Site) (p : XY.Charge Site) :
    corr (XY.freeState β) (relabel (o + ·) p) = corr (XY.freeState β) p := by
  let f (σ : SpinConfiguration 2) := XY.re (p (fun x => XY.point (σ x)))
  have hf : Continuous f := XY.continuous_re.comp ((map_continuous p).comp
    (continuous_pi fun x => XY.point.continuous.comp (continuous_apply x)))
  have ht := integral_translate o (XY.freeState β) hf
  rw [(translationInvariant_iff _).mp (Return.Active.band β).regular.reflection.stationary o] at ht
  exact ht.symm

theorem free_word {Λ : Finset Site} {q : ↥Λ → ℝ} (hq : q ≤ 1)
    (F : Site → ↥Λ) (o : Site) (X Y : List Site)
    (hx : ∀ x ∈ X, (F x).val = o+x) (hy : ∀ y ∈ Y, (F y).val = o+y) :
    let G := freeGraph (in_band β.property).1.le Λ
    XY.fourier G.charge (G.weaken q) (labels (X.map F) / labels (Y.map F)) ≤
      corr (XY.freeState β) (labels X / labels Y) := by
  intro G
  refine (FixedCenter.Four.Word.fourier_mono _ (G.weaken_nonneg q)
    (G.weaken_mono hq) _).trans ?_
  rw [Bridge.Graph.weaken_one]
  refine (Return.free_charge (in_band β.property).1.le _).trans_eq ?_
  rw [← free_shift β o (labels X / labels Y),map_div,map_div,
    relabel_labels,relabel_labels,relabel_labels,relabel_labels,List.map_map,List.map_map,
    List.map_congr_left (f := Subtype.val ∘ F) (g := (o + ·)) hx,
    List.map_congr_left (f := Subtype.val ∘ F) (g := (o + ·)) hy]

theorem free_residual {Λ : Finset Site} {q : ↥Λ → ℝ} (hq : q ≤ 1)
    (F : Site → ↥Λ) (o : Site) (X Y : List Site)
    (hx : ∀ x ∈ X, (F x).val = o+x) (hy : ∀ y ∈ Y, (F y).val = o+y)
    (a b : ↥Λ → ℕ) (he : XY.Current.monomial XY.evaluation a / XY.Current.monomial XY.evaluation b =
      labels (X.map F) / labels (Y.map F)) :
    Sector.residual (freeGraph (in_band β.property).1.le Λ) q a b ≤
      corr (XY.freeState β) (labels X / labels Y) := by
  refine (Sector.residual_mono _ hq a b).trans ?_
  rw [Sector.residual_one,he,← (freeGraph (in_band β.property).1.le Λ).weaken_one]
  exact free_word (β := β) le_rfl F o X Y hx hy

theorem free_anchor (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hC : 0 < C) :
    ∃ A > (0:ℝ), ∀ (β : Band) (s i L : ℕ), 128 ≤ L → 6*2^(i+1) ≤ s →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^(i+1)) →
      ∀ N : ℕ, ∀ o : Site, (∀ x ∈ box (3*s), o+x ∈ box N) →
      ∀ q, q ≤ 1 →
      Anchor (freeGraph (in_band β.property).1.le (box N)) q (place N o) β A
        (amplitude (XY.freeState β) (2^(i+1))) s (2^(i+1)) L := by
  obtain ⟨A,hA,h⟩ := Axis.anchor hρ hρ' hC
  refine ⟨A,hA,?_⟩
  intro β s i L hL hs hr N o ho q hq z hz v hv hD x hx w hw hgap
  exact (free_four (β := β) hq (place_eq ho _ (tile_subset hs hz hx))
    (place_eq ho _ (tile_subset hs hz hw)) (place_eq ho _ hv)).trans
    (h β i hr z x w v hx hgap ((Nat.mul_le_mul_right _ hL).trans hD))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
