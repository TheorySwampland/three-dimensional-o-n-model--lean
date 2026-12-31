module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Moment
import Mathlib.Tactic.Positivity

/-! Price the extensive energy and the central test on the original
fine law. No output resolution or comparison of distinct laws is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (mean_lift)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Reverse (normAt)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N k : ℕ} {δ D : ℝ} {H : Layers A}
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x)

theorem moment_iff (hk : 0 < k) (f : Word A N → ℝ) :
    Moment (table q hq (box N)) k D f ↔ normAt q k f ≤ D :=
  ⟨fun h => (h.expand hk).2,fun h => NormLE.word ⟨Transport.expand_memLp ..,h⟩ hk hq⟩

theorem partial_price (hk : 0 < k) (hδ : 0 < δ) (hf : Decays q k δ D H) (N : ℕ) :
    Moment (table q hq (box N)) k (((N+1:ℕ):ℝ)*D) (partialWord H N) := by
  let S := ↥(range (N+1))
  let g (j : S) := H j.val ∘ extract (Nat.lt_succ_iff.mp (mem_range.mp j.property))
  have h (j : S) (_ : j ∈ univ) : Moment (table q hq (box N)) k D (g j) := by
    have ht : Image (table q hq (box N)) (table q hq (box j.val))
        (extract (Nat.lt_succ_iff.mp (mem_range.mp j.property))) :=
      Image.of_mean (mean_lift hq (box_subset (Nat.lt_succ_iff.mp (mem_range.mp j.property))))
    exact (ht.moment _).mpr ((moment_iff hq hk _).mpr (hf.column hδ _))
  have hs := Moment.sum _ hk hf.nonneg h
  rw [card_univ,Fintype.card_coe,card_range] at hs
  exact hs

theorem central_price (hh : Homogeneous q) (hk : 0 < k)
    (hδ : 0 < δ) (hf : Decays q k δ D H) (m N : ℕ) :
    Moment (table q hq (box (combine N m))) k
      ((box m).card*(((N+1:ℕ):ℝ)*D)) (central m N H) := by
  let g (v : ↥(box m)) := partialWord H N ∘ crop (move_inside v.property (child_room m N))
  have h (v : ↥(box m)) (_ : v ∈ univ) :
      Moment (table q hq (box (combine N m))) k (((N+1:ℕ):ℝ)*D) (g v) :=
    ((table_crop hq hh (move_inside v.property (child_room m N))).moment _).mpr
      (partial_price hq hk hδ hf N)
  have hs := Moment.sum _ hk (mul_nonneg (Nat.cast_nonneg _) hf.nonneg) h
  rw [card_univ,Fintype.card_coe] at hs
  exact hs

theorem energy_price (hh : Homogeneous q) (hk : 2 ≤ k)
    (hδ : 0 < δ) (hD : 0 < D) (hf : Decays q k δ D H) (N : ℕ) :
    Moment (table q hq (box N)) k (8*D*(1+(N:ℝ))^3) (energy H N) := by
  obtain ⟨_,_,hb⟩ := layer_budget hδ
  rw [moment_iff hq (by omega : 0 < k),normAt,expand_energy hh]
  exact (hb hh hk hD hf (le_refl N)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
end
