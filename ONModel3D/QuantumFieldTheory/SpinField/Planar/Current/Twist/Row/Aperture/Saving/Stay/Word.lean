module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Order

/-! Convert the failure on one pair of complete words into a price
at its original time mark. Every occurrence of the root is retained. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Amplitude (before rest)
open Cut (partsCost integratePair inspect defect)
open scoped ENNReal Classical

variable {I E : Type} {D H : I → Prop} {T : Test I}
    {Y : Finset I} {Q : (I → ℝ) → Prop} {P : Prop}
    {m : ℝ} {i j a b c d : List I}

private theorem first (D : I → Prop) (u : List I) :
    ∀ z ∈ before D u, D z := by
  induction u with
  | nil => simp [before]
  | cons z u ih =>
    by_cases hz : D z
    · unfold before at *
      simpa [hz] using ih
    simp [before,hz]

private theorem whole (D : I → Prop) (u : List I) :
    before D u ++ rest D u = u := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    by_cases hz : D z
    · unfold before rest at *
      simp [hz,ih]
    simp [before,rest,hz]

private theorem tail (hDH : ∀ z, D z → H z) (u : List I) :
    rest H (rest D u) = rest H u := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    unfold rest at *
    by_cases hz : D z
    · simp [hz,hDH z hz,ih]
    simp [hz]

variable [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

theorem first_charge (h : Screen D H T Q m)
    (hi : ∀ z ∈ i, D z) (hj : ∀ z ∈ j, D z)
    (ha : ∀ z ∈ a, H z) (hb : ∀ z ∈ b, H z)
    (hc : ¬ P → ∀ z ∈ c, z ∉ Y) (hd : ¬ P → ∀ z ∈ d, z ∉ Y) :
    partsCost i j (fun _ p => partsCost a b (defect g T p c d) p) 1 ≤
      partsCost (i++(j++a)) (b++(c++d)) (gate Y (3*m) P Q (Z g)) 1 := by
  rw [partsCost,partsCost,Signed.integrate_append i,Signed.integrate_append j]
  refine supported zero_le_one hi fun _ hi' => supported hi'.1 hj fun p hp =>
    supported hp.1 ha fun r hr => ?_
  rw [Signed.integrate_append b]
  refine supported hr.1 hb fun s hs => ?_
  unfold defect
  split
  · exact bot_le
  rename_i hn
  refine supported (D := fun z => z ∈ c++d) hs.1 (fun _ hz => hz) fun t ht =>
    h.initial Y (Z g) (hi'.trans hp) hr hs ht.1 ht.2.1 (fun hP => ?_) hn
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [ht.2.2 z (fun he => List.mem_append.mp he |>.elim
    (fun hh => hc hP z hh hz) (fun hh => hd hP z hh hz))]

theorem word_price (h : Screen D H T Q m) (hDH : ∀ z, D z → H z) (u v : List I)
    (hu : ¬ P → ∀ z ∈ rest H u, z ∉ Y) (hv : ¬ P → ∀ z ∈ rest H v, z ∉ Y) :
    integratePair D (inspect g H T) 1 u v ≤
      partsCost u v (gate Y (4*m) P Q (Z g)) 1 := by
  have hc : ¬ P → ∀ z ∈ rest H (rest D u), z ∉ Y := by
    rw [tail hDH]; exact hu
  have hd : ¬ P → ∀ z ∈ rest H (rest D v), z ∉ Y := by
    rw [tail hDH]; exact hv
  refine (first_charge g h (first D u) (first D v) (first H (rest D u)) (first H (rest D v))
    hc hd).trans ((h.shift (measurable_Z g) (first D v) hc _ _ _ _).trans_eq ?_)
  rw [whole,whole,whole,whole]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
