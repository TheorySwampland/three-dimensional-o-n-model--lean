module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Distinct
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Shell

/-! A cross-window bound only uses the range of the three factors on
the two fixed supports. At this point no rate is needed for continuity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Scaling Scaling.Collision Filter
open Estimate (Pair)
open Gram (physical)
variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

open Ordered
variable {P Q : Pair} {p q C B H : ℝ} {i j : Item H}

theorem cross (h : Quad.Data ν S z μ Δ α) (hb : Estimate.Book ν z Δ α C)
    (hB : Budget Δ α H C B) (hP : Shape H P) (hQ : Shape H Q) (hp : 0 < p) (hq : 0 < q)
    (hi : Valid H p i.1 q) (hj : Valid H p j.1 q) (hij : Gap H i.1 j.1) {a r : ℝ}
    (ha : ∀ T ∈ region i.2.Y, ∀ U ∈ region j.2.Y, |combo ν z α p i.1 j.1 q P T U Q - a| < r) :
    ∀ᶠ k : ℕ in atTop, ∀ W V : Plan,
      Fits ν z μ Δ k i.1 W i.2.Y → Fits ν z μ Δ k j.1 V j.2.Y →
      |actual ν z Δ α P Q p q i.1 j.1 k W V - a| ≤ r + loss Δ H B i.1 j.1 := by
  let e := r + loss Δ H B i.1 j.1
  have hm (T : Pair) (hT : T ∈ region i.2.Y) (U : Pair) (hU : U ∈ region j.2.Y) :
      a-e < normed (physical ν z) Δ α p i.1 j.1 q P T U Q ∧
      normed (physical ν z) Δ α p i.1 j.1 q P T U Q < a+e := by
    have hu := ordered h hb hB hP (i.2.shell T hT) (j.2.shell U hU) hQ
      hp hi.1 hj.1 hq hi.2.1 hij hj.2.2
    unfold e loss
    constructor <;> linarith only [(abs_lt.mp (ha T hT U hU)).1,
      (abs_lt.mp (ha T hT U hU)).2,(abs_le.mp hu).1,(abs_le.mp hu).2]
  have ht := transfer h (region_compact i.2.good) (region_compact j.2.good)
    (fun T hT U hU => distinct (hP.scale hp) ((i.2.shell T hT).scale hi.1)
      ((j.2.shell U hU).scale hj.1) (hQ.scale hq) hi.2.1 hij hj.2.2)
    hm hp hq hi.1 hj.1
  filter_upwards [ht] with k hk W V hw hv
  obtain ⟨hx,hy⟩ := hk W V hw.1 hv.1
  change |actual ν z Δ α P Q p q i.1 j.1 k W V - a| ≤ e
  rw [actual,abs_le]
  constructor <;> linarith only [hx,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
