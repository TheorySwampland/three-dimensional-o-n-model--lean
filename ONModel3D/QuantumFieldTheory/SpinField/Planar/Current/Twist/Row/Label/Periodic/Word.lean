module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Strict
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! One periodic volume threshold for all neutral words of bounded
length in a fixed finite set, with repetitions and all translations.
Strict positivity of each neutral coefficient absorbs the error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open PhaseDiagram.Decay.Growth (table)
open Current.Field.Trail (word point_coord)
open Critical.Charge (coord)
open Bridge
open Bridge.Arm (labels labels_cons labels_nil)
open Dipole (corr)
open Region (place graph)
open scoped ComplexConjugate

private theorem word_labels {I : Type} (p : Site → I) (X : List Site) :
    word p (X : Multiset Site) = labels (X.map p) := by
  induction X with
  | nil => simp [word]
  | cons x X ih =>
    rw [show ((x::X : List Site) : Multiset Site) = x ::ₘ (X : Multiset Site) from rfl,word,Multiset.map_cons,Multiset.prod_cons]
    change XY.evaluation (p x) * word p X = _
    rw [List.map_cons,labels_cons,ih]

private theorem coord_labels (σ : SpinConfiguration 2) (X : List Site) :
    ((labels X (fun x => XY.point (σ x))) : ℂ) =
      ((X : Multiset Site).map fun x => coord 0 1 (σ x)).prod := by
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [show ((x::X : List Site) : Multiset Site) = x ::ₘ (X : Multiset Site) from rfl, Multiset.map_cons,Multiset.prod_cons,labels_cons]
    change (XY.point (σ x) * labels X (fun y => XY.point (σ y)) : Circle).val = _
    rw [Circle.coe_mul,point_coord,ih]

theorem table_labels (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y : List Site) :
    table 0 1 ν X Y = corr ν (labels X / labels Y) := by
  rw [Decay.Growth.Chain.table_eq,corr]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change _ = XY.re (labels X (fun y => XY.point (σ y)) / labels Y (fun y => XY.point (σ y)))
  rw [XY.re,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,coord_labels,coord_labels,
    map_multiset_prod,Multiset.map_map]
  rfl

private theorem simultaneous (V : Finset Site) (m : ℕ) (P : List Site → Side → Prop)
    (h : ∀ X, ∀ᶠ L in atTop, P X L) :
    ∀ᶠ L in atTop, ∀ X : List Site, X.length ≤ m → (∀ x ∈ X, x ∈ V) → P X L := by
  induction m generalizing P with
  | zero =>
    filter_upwards [h []] with L he X hX _
    have hx : X = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hX)
    rwa [hx]
  | succ m ih =>
    have ht : ∀ᶠ L in atTop, ∀ x ∈ V, ∀ X : List Site, X.length ≤ m →
        (∀ y ∈ X, y ∈ V) → P (x::X) L :=
      (eventually_all_finset V).mpr fun x _ => ih (fun X => P (x::X)) (fun X => h (x::X))
    filter_upwards [h [],ht] with L he hl X hX hm
    cases X with
    | nil => exact he
    | cons x X =>
      exact hl x (hm _ List.mem_cons_self) X (Nat.le_of_succ_le_succ hX)
        (fun y hy => hm y (List.mem_cons_of_mem _ hy))

theorem eventual_words (V : Finset Site) (m : ℕ) :
    ∀ᶠ L : Side in atTop, ∀ X : List Site, X.length ≤ m → (∀ x ∈ X, x ∈ V) →
      ∀ Y : List Site, Y.length ≤ m → (∀ y ∈ Y, y ∈ V) → X.length = Y.length →
      ∀ o : Cube L, ∀ q, q ≤ 1 →
      XY.fourier (Region.graph L).charge ((Region.graph L).weaken q)
        (labels (X.map (place o)) / labels (Y.map (place o))) ≤
        2 * corr (XY.freeState betaChi) (labels X / labels Y) := by
  apply simultaneous
  intro X
  apply simultaneous
  intro Y
  by_cases h : X.length = Y.length
  · have hp : 0 < corr (XY.freeState betaChi) (labels X / labels Y) :=
      Bridge.Separation.neutral_pos betaChi_pos X Y h
    have he : table 0 1 (XY.freeState betaChi) X Y <
        2 * corr (XY.freeState betaChi) (labels X / labels Y) := by
      rw [table_labels]
      exact lt_mul_of_one_lt_left hp one_lt_two
    filter_upwards [eventual_word X Y he] with L hL _ o q hq
    refine (FixedCenter.Four.Word.fourier_mono _ ((Region.graph L).weaken_nonneg q)
      ((Region.graph L).weaken_mono hq) _).trans ?_
    rw [Bridge.Graph.weaken_one,← word_labels,← word_labels]
    exact hL o
  exact Eventually.of_forall fun _ he => (h he).elim

theorem eventual_residual (V : Finset Site) (m : ℕ) :
    ∀ᶠ L : Side in atTop, ∀ o : Cube L, ∀ q, q ≤ 1 →
      ∀ X Y : List Site, X.length = Y.length → X.length ≤ m →
      (∀ x ∈ X, x ∈ V) → (∀ y ∈ Y, y ∈ V) →
      ∀ a b : Cube L → ℕ,
      XY.Current.monomial XY.evaluation a / XY.Current.monomial XY.evaluation b =
        labels (X.map (place o)) / labels (Y.map (place o)) →
      Sector.residual (Region.graph L) q a b ≤
        2 * corr (XY.freeState betaChi) (labels X / labels Y) := by
  filter_upwards [eventual_words V m] with L hL o q hq X Y h hm hx hy a b he
  refine (Sector.residual_mono _ hq a b).trans ?_
  rw [Sector.residual_one,he,← (Region.graph L).weaken_one]
  exact hL X hm hx Y (h ▸ hm) hy h o 1 le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic
