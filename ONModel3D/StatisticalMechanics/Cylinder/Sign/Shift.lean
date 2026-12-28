module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Toll
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Drag
import Mathlib.Tactic

/-! Transport of the two ends along possibly overlapping routes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}
variable {B β t : ℝ} {n : ℕ} {E : I → I → Prop} {x : I → ℝ} {i j k l : I} {S U V : Finset I}

theorem Data.drag_pair (d : Data A c B) (hβ : 0 < β) (hE : ∀ i k, E i k → β ≤ A i k)
    (hn : 0 < n) (hx : 0 ≤ x) (p : Route E i k U) (q : Route E j l V)
    (hU : U ⊆ S) (hV : V ⊆ S) :
    gain β n ^ S.card * gain β n ^ S.card * weight x U * weight x V *
      entry A c k l (dilate S (-(n : ℝ)⁻¹) x) ≤ entry A c i j x := by
  let δ := -(n : ℝ)⁻¹ / 2
  let y := dilate S δ x
  let z := dilate S δ y
  have h₀ := fraction_pos n
  have h₁ := (fraction_lt hn).le
  have hδ : δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) two_pos.le
  have hy : 0 ≤ y := dilate_nonneg _ _ hx
  have hz : 0 ≤ z := dilate_nonneg _ _ hy
  have he (r : I → ℝ) (a : I) (ha : a ∈ S) : dilate S δ r a = fraction n * r a :=
    ite_eq_left ha
  have hd (r : I → ℝ) (hr : 0 ≤ r) : dilate S δ r ≤ r := by
    simpa using dilate_mono S hδ hr
  have hf : ∀ a, fraction n * x a ≤ y a := by
    intro a
    by_cases ha : a ∈ S
    · exact (he x a ha).ge
    simpa [y, dilate, ha] using mul_le_of_le_one_left (hx a) h₁
  have hq := gain_pos hβ hn
  have hp₁ := d.drag_scale hβ.le hE h₀.le h₁ hq.le (gain_le β n) (min_le_right _ _)
    hx hy (hd x hx) (fun a => mul_le_of_le_one_left (hx a) h₁) p hU
    (fun a ha => (he _ a ha).le) j
  have hp₂ := d.drag_scale hβ.le hE h₀.le h₁ hq.le (gain_le β n) (min_le_right _ _)
    hx hz (hd y hy) hf q hV (fun a ha => (he _ a ha).le) k
  rw [entry_comm d.symm l k, entry_comm d.symm j k] at hp₂
  have hz' : z = dilate S (-(n : ℝ)⁻¹) x := by
    unfold z y
    rw [dilate_dilate, show δ + δ = -(n : ℝ)⁻¹ from add_halves _]
  rw [← hz']
  exact (le_of_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left hp₂ (mul_nonneg (pow_nonneg hq.le _) (weight_nonneg x U))).trans hp₁)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
