module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Geometry

/-! If a marked bridge has no return, neither arm can visit the
inner closed ball after first leaving the outer open ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

open Scaling.Record
open Saving (Cell ball)
open Saving.Amplitude (rest)

theorem suffix_out {N : ℕ} {x : Cell N} (U : Cell N × Cell N) {u v : List (Cell N)}
    (hu : u.head? = some x) (hv : v.head? = some x) {R S : ℝ} (hR : 0 ≤ R)
    (h : ¬ Contact.Return x.val R S ((U.1.val,U.2.val),u.reverse ++ v.tail)) :
    (∀ i ∈ rest (ball x.val S) u, R < dist i.val x.val) ∧
    (∀ i ∈ rest (ball x.val S) v, R < dist i.val x.val) := by
  have outside (i : Cell N) (hi : i ∈ rest (ball x.val S) u ++ rest (ball x.val S) v) :
      R < dist i.val x.val := by
    apply lt_of_not_ge
    intro hd
    have he (y : Site) (hy : y = x.val ∨ y = i.val) : dist y x.val ≤ R := by
      rcases hy with rfl | rfl
      · rwa [dist_self]
      exact hd
    have hs : Contact.Inside x.val x.val i.val S ((U.1.val,U.2.val),u.reverse ++ v.tail) :=
      fun a b c hab hbc ha hc => lt_of_not_ge fun hb =>
        h ⟨a,b,c,hab,hbc,he _ ha,hb,he _ hc⟩
    exact Saving.Amplitude.tails hu hv hs hi
  exact ⟨fun i hi => outside i (List.mem_append.mpr (.inl hi)),
    fun i hi => outside i (List.mem_append.mpr (.inr hi))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover
