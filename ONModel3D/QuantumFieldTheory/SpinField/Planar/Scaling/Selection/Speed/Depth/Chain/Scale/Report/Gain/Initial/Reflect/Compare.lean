module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Upper
import Mathlib.Tactic.Linarith

/-! Compare two same-sign clumps using the earlier fine-level
reading. Its two means are exactly the two coarse masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q p' q' : Letters A} {K m n r R : ℕ} {b b' : Bands K} {j : Fin (K^2+1)}
    {T T' : Word A m → ℝ} {θ δ η η' t u : ℝ} {O N O' N' : Set (Word A R)} {z w : Site}

theorem Screen.compare (h : Screen p q T θ δ t r n O N)
    (h' : Screen p' q' T' θ δ t r n O' N')
    (hP : Homogeneous p) (hQ : Homogeneous q)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hp' : ∀ x, 0 < entries p' (box R) x) (hq' : ∀ x, 0 < entries q' (box R) x)
    (hδ : 0 ≤ δ) (hm : StatisticalMechanics.move z (box m) ⊆ box R)
    (hz : StatisticalMechanics.move z (box (b.core j)) ⊆ box n)
    (hw : StatisticalMechanics.move w (box (b.core j)) ⊆ box n)
    (hd : Disjoint (StatisticalMechanics.move z (box (b.core j)))
      (StatisticalMechanics.move w (box (b.core j))))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : u + t ≤ 2*η - (box n).card*δ)
    (hη' : 0 ≤ η') (ht : 0 ≤ t) (hr : r + m + b'.span ≤ n)
    (e : Bool × Bool) (F : Word A R → ℝ) (hF : ∀ x, 0 ≤ F x) (hF' : ∀ x, F x ≤ 1)
    (hl : gross p' F = chance p (box R) (Reflect.twin p q T θ δ η b z w j e))
    (hl' : gross q' F = chance q (box R) (Reflect.twin p q T θ δ η b z w j e)) :
    let Γ : Set (Word A R) := Reflect.twin p q T θ δ η b z w j e
    u/3 * both p q (box R) Γ ≤
      ((K : ℝ)*η' + ((box n).card : ℝ)*δ + t) * both p q (box R) Γ +
      (amount p' q' F O' + both p' q' (box R) N' +
        both p' q' (box R) (crowd p' q' T' θ δ n K b'.gap) +
        ∑ i ∈ box n, ∑ j', ∑ e', amount p' q' F (occurs p' q' T' θ δ η' b' i j' e')) +
      2 * (exp (-θ) + both p q (box R) (Γ ∩ O) + both p q (box R) N +
        ∑ i ∈ away (box n) b j z w, both p q (box R) (Γ ∩ fault p q T θ δ i)) := by
  intro Γ
  have h₁ := h.lower hP hQ hp hq hδ hm hz hw hd hu hu' hs e
  have h₂ := h'.upper hp' hq' hF hF' hη' hδ ht hr
  rw [hl, hl'] at h₂
  exact h₁.trans (add_le_add h₂ le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
