module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Inspection

/-! Pass from the order of the two exits to the order along the
original bridge. The two small prefixes may have common vertices.
Only the last unread tail must avoid the marked cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Cut (partsCost)
open scoped ENNReal Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D H : I → Prop} {T : Test I}
    {Y : Finset I} {Q : (I → ℝ) → Prop} {P : Prop}
    {F : Reading I} {m : ℝ} {p q r t : I → ℝ} {i j a b c d : List I}

omit [Fintype I] [DecidableEq I] in
private theorem untouched (hc : ∀ z ∈ c, z ∉ Y)
    (hr : Kept (fun z => z ∈ c) p r) : Marked.stay Y p = Marked.stay Y r :=
  Finset.sum_congr rfl fun z hz => by rw [hr.2.2 z (fun h => hc z h hz)]

theorem Screen.put (h : Screen D H T Q m) (hf : Measurable F)
    (hj : ∀ z ∈ j, D z) (hc : ¬ P → ∀ z ∈ c, z ∉ Y)
    (b d : List I) (hp : 0 ≤ p) (h1 : p ≤ 1) :
    partsCost j (b++(c++d)) (gate Y (3*m) P Q F) p ≤
      partsCost c (j++(b++d)) (gate Y (4*m) P Q F) p := by
  let G := gate Y (4*m) P Q F
  have hm : Measurable (G p) :=
    (measurable_gate Y (4*m) P h.measurable hf).comp measurable_prodMk_left
  have hu : partsCost j (b++(c++d)) (gate Y (3*m) P Q F) p ≤
      integrate j (integrate (b++(c++d)) (G p)) p := by
    refine supported hp hj fun r hr => ?_
    exact supported (D := fun _ => True) hr.1 (fun _ _ => trivial) fun t ht =>
      h.grow Y P F h1 hr ht.1 ht.2.1
  refine hu.trans ?_
  rw [Signed.integrate_append b _ _,Signed.integrate_append c _ _,
    ← Signed.integrate_append j b,integrate_comm (j++b) c (measurable_integrate d hm)]
  refine supported (D := fun z => z ∈ c) hp (fun _ hz => hz) fun r hr => ?_
  have hg : G p = G r := gate_eq fun hn => untouched (hc hn) hr
  rw [hg,Signed.integrate_append]
  change _ ≤ integrate (j++(b++d)) (G r) r
  rw [Signed.integrate_append,Signed.integrate_append]

theorem Screen.shift (h : Screen D H T Q m) (hf : Measurable F)
    (hj : ∀ z ∈ j, D z) (hc : ¬ P → ∀ z ∈ c, z ∉ Y)
    (i a b d : List I) :
    partsCost (i++(j++a)) (b++(c++d)) (gate Y (3*m) P Q F) 1 ≤
      partsCost (i++(a++c)) (j++(b++d)) (gate Y (4*m) P Q F) 1 := by
  have hm : Measurable fun r => integrate (b++(c++d)) (gate Y (3*m) P Q F r) r :=
    measurable_integrate' _ (F := gate Y (3*m) P Q F)
      (measurable_gate Y _ P h.measurable hf) measurable_id
  rw [partsCost,partsCost,Signed.integrate_append i,Signed.integrate_append i,
    Signed.integrate_append j,Signed.integrate_append a,integrate_comm j a hm]
  rw [← Signed.integrate_append i a,← Signed.integrate_append i a]
  exact integrate_mono _ zero_le_one le_rfl fun _ hp h1 => h.put hf hj hc b d hp h1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
