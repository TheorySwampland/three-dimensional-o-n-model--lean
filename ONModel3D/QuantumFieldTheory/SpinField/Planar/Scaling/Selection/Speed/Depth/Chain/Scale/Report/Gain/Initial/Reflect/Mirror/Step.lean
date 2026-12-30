module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Mirror.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Compare
import Mathlib.Tactic.Positivity

/-! The same-sign mirror bound before taking the maximum over sides and tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference Real
open Recovery.Letter (Word)
open scoped Classical

variable {L : Type} [Nonempty L] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p q p' q' : Letters L} {K m n r R : ℕ} {b b' : Bands K} {j : Fin (K^2+1)}
    {T T' : Word L m → ℝ} {κ β d g A C ζ θ φ U : ℝ}
    {O N O' N' : Set (Word L R)} {z w : Site}

/-- Compare the coarse test pair with the same reading on the fine
word. Only the estimates of the individual intersections are needed. -/
theorem Screen.mirror (h : Screen p q T κ (sqrt d) (d^(1/40:ℝ)) r n O N)
    (h' : Screen p' q' T' κ (sqrt d) (d^(1/40:ℝ)) r n O' N')
    (hb : Mirror.Budget K β d g A C ζ)
    (hP : Homogeneous p) (hQ : Homogeneous q)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hp' : ∀ x, 0 < entries p' (box R) x) (hq' : ∀ x, 0 < entries q' (box R) x)
    (hm : StatisticalMechanics.move z (box m) ⊆ box R)
    (hz : StatisticalMechanics.move z (box (b.core j)) ⊆ box n)
    (hw : StatisticalMechanics.move w (box (b.core j)) ⊆ box n)
    (hd : Disjoint (StatisticalMechanics.move z (box (b.core j)))
      (StatisticalMechanics.move w (box (b.core j))))
    (hr : r + m + b'.span ≤ n) (hV : ((box n).card : ℝ) ≤ C*d^(-(1/10:ℝ)))
    (hU : 0 ≤ U) (hθ : 0 ≤ θ) (hθ' : θ ≤ 2*g) (hφ : θ+ζ ≤ φ) (hφ' : φ ≤ 2*g)
    (hκ : exp (-κ) ≤ d^A) (hN : both p q (box R) N ≤ d^A) (hN' : both p' q' (box R) N' ≤ d^A)
    (hbad : both p' q' (box R) (crowd p' q' T' κ (sqrt d) n K b'.gap) ≤ d^A)
    (e : Bool × Bool) (F : Word L R → ℝ) (hF : ∀ x, 0 ≤ F x) (hF' : ∀ x, F x ≤ 1) :
    let Γ : Set (Word L R) := Reflect.twin p q T κ (sqrt d) (4*d^θ) b z w j e
    let f := both p q (box R) Γ
    gross p' F = chance p (box R) Γ → gross q' F = chance q (box R) Γ →
    both p q (box R) (Γ ∩ O) ≤ C*d^(1/10:ℝ)*f + C*d^(20*g)*U^2 →
    amount p' q' F O' ≤ C*d^(1/10:ℝ)*f + C*d^(20*g)*U^2 →
    (∀ i ∈ away (box n) b j z w, both p q (box R) (Γ ∩ fault p q T κ (sqrt d) i) ≤
      C*d^(1/6:ℝ)*U^2) →
    (∀ i ∈ box n, ∀ j' e', amount p' q' F (occurs p' q' T' κ (sqrt d) (4*d^φ) b' i j' e') ≤
      C*d^(1/5:ℝ)*f + C*d^(20*g)*Wall.decay β i*U^2) →
    sqrt f ≤ d^(6*g)*U + d^(A/3) := by
  intro Γ f hl hl' hO hO' hw₀ hw₁
  have hp₀ := hb.pos
  have hs := h.compare h' hP hQ hp hq hp' hq' (sqrt_nonneg _) hm hz hw hd
    (Real.rpow_nonneg hp₀.le θ) (Real.rpow_le_one hp₀.le hb.small hθ)
    (hb.threshold θ _ hθ' hV) (by positivity : 0 ≤ 4*d^φ) (by positivity) hr e F hF hF' hl hl'
  exact hb.gain _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sdiff_subset.trans sdiff_subset)
    hV hθ' hφ hφ' (both_nonneg _ _ _) hU hs hκ hN hN' hbad hO hO' hw₀ hw₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
