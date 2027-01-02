module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Shift
import Mathlib.Tactic.Positivity

/-! The sparse law pays for the full reveal of the actual support. The measured probability of each row agrees with the same physical law that bounds the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base

open Filter Finset PowerSeries Reference WordJet
open Real (exp)
open scoped Classical Topology

variable {j K k i s h d n m : ℕ} {M D A₀ ε C₀ : ℝ}
open TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ}
    {L : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {S : Finset Site} {x y : X} {a : Fin 2 → A → ℝ} {u : List Signal.Mark}

theorem price (h : Production l T L U) (B k : ℕ) (hB : 10 ≤ B)
    (hε : 0 < ε) :
    ∀ᶠ z in late l T, ∀ hp : Baseline U z.1 (-(z.2:ℤ)), ∀ x, ‖x‖ ≤ 1 →
      ∀ S ⊆ box ⌈exp (B*(z.2:ℝ))⌉₊, S.card ≤ z.2^10 →
      (table hp S x).price (Kernel.reveal id) k 2 ≤ exp (ε*z.2)^2 := by
  filter_upwards [later_iff.mpr (h.sparse k 2 B ε hε),
    late_high.eventually (eventually_ge_atTop 1)] with z hz hj hp x hx S hS hc
  rw [table_price]
  let V : Kernel (↥S → A) (↥S → A) := Kernel.reveal id
  have ht : Survey.Sensed L (z.2^B) 0 V.prob := by
    exact ⟨S,Subset.rfl,hc.trans (Nat.pow_le_pow_right hj hB),V.prob,V.privateLaw,rfl⟩
  exact (hz x hx S hS V.prob 0 (Nat.zero_le _) ht).trans
    (le_self_pow₀ (Real.one_le_exp_iff.mpr (by positivity)) (by decide))

variable [MeasurableSpace A] {q : Letters A}

theorem base (hp : Baseline U s (-(j:ℤ)))
    (hq : ∀ S v, Selection.Path.origin (U (-(j:ℤ)) S v s) = entries q S v)
    (S : Finset Site) (x : X) (v : ↥S → A) :
    (table hp S x).base v = entries q S v :=
  (TreeJet.origin _ _).trans (hq S v)

theorem base_test (hq : ∀ S v, Selection.Path.origin (U (-(j:ℤ)) S v s) = entries q S v)
    (f : (↥S → A) → ℝ) :
    Profile.base (Profile.test U s (-(j:ℤ)) f) = Meet.Mixing.mean q S f := by
  rw [Profile.base,Profile.test_zero,Meet.Mixing.mean]
  exact sum_congr rfl fun y _ => by rw [hq,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
