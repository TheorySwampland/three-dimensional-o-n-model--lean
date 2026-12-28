module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Average

/-! The ramp panel as a scalar paired table on a finite lattice.
Each site in its support contributes exactly two scalar observations. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open StatisticalMechanics Finset
open Ramp (Panel)
variable {K L : Type} [Fintype K] [Fintype L] {I : Type} [DecidableEq I]

namespace Channel

def price (A : Channel I K) (x : I) := ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k ^ 2

theorem price_nonneg (A : Channel I K) (x : I) : 0 ≤ A.price x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem price_join (A : Channel I K) (B : Channel I L) (x : I) :
    (A.join B).price x = A.price x + B.price x := by
  rw [price,sum_filter,Fintype.sum_sum_type,price,sum_filter,price,sum_filter]
  rfl

theorem price_scale (A : Channel I K) (x : I) (t : ℝ) :
    (A.scale t).price x = t^2 * A.price x := by
  rw [price,price,mul_sum]
  exact sum_congr rfl fun i _ => mul_pow _ _ _

end Channel

variable {Λ : Finset Site} (P : Panel) (X : ℝ) (hp : P.support ⊆ Λ)

def panel : Channel ↥Λ (↥P.support × Fin 2) :=
  Channel.paired (fun x : ↥P.support => (⟨x.val, hp x.property⟩ : ↥Λ))
    (fun x => Real.sqrt (P.weight x.val / X))

theorem panel_nonneg (i) : 0 ≤ (panel P X hp).amp i := Real.sqrt_nonneg _

theorem panel_site (i : ↥P.support × Fin 2) : ((panel P X hp).atSite i).val = i.1.val := rfl

theorem panel_sq (hX : 0 < X) {M : ℝ} {V : Finset Site} (h : P.Fits V M)
    (i : ↥P.support × Fin 2) :
    (panel P X hp).amp i ^ 2 ≤ M/X := by
  change Real.sqrt (P.weight i.1.val / X) ^ 2 ≤ _
  rw [Real.sq_sqrt (div_nonneg (h.2 i.1.val i.1.property).1 hX.le)]
  exact div_le_div_of_nonneg_right (h.2 _ i.1.property).2 hX.le

theorem panel_price (hX : 0 < X) {M : ℝ} (hM : 0 ≤ M) {V : Finset Site}
    (h : P.Fits V M) (x : ↥Λ) :
    (panel P X hp).price x ≤ 2 * (M/X) := by
  let U := univ.filter fun k : ↥P.support × Fin 2 => (panel P X hp).atSite k = x
  have hu : U.card ≤ 2 := by
    have hi : Set.InjOn Prod.snd (U : Set (↥P.support × Fin 2)) := by
      intro a ha b hb he
      have he' : (panel P X hp).atSite a = (panel P X hp).atSite b :=
        (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      exact Prod.ext (Subtype.ext (congrArg (Subtype.val : ↥Λ → Site) he')) he
    have hc : U.card ≤ Fintype.card (Fin 2) := by
      rw [← card_image_of_injOn hi]
      exact card_le_univ _
    simpa using hc
  refine (sum_le_card_nsmul _ _ (M/X) fun i _ => panel_sq P X hp hX h i).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (div_nonneg hM hX.le)


end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
