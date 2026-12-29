module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Price.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A table with a restored root and up to two other double charges.
Only two ordinary endpoints may be close. If they coincide their
combined charge is treated as a further double charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Price

open NonGaussian StatisticalMechanics.PhaseDiagram
open Dipole.Label (Far)
open NonGaussian.Threshold (betaChi_pos axial free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Current.Twist.Row.Label.Moment (leftWord)
open Scaling.Thermal.Length

open Thermal.Length
variable {τ : Length.Band}

def entry (τ : Length.Band) (x : Site) (Y P N : List Site) := Dipole.corr (XY.freeState τ) (leftWord [x] Y P N)

theorem entry_nonneg (x : Site) (Y P N : List Site) : 0 ≤ entry τ x Y P N :=
  (Return.Active.band τ).corr_nonneg _

structure Rates (τ : Length.Band) (r s : ℕ) (C : ℝ) : Prop where
  pair : ∀ x a b, [x,a,b].Pairwise (Far s) →
    entry τ x [] [] [a,b] ≤ C * amplitude (XY.freeState τ) (r/4) * axial (XY.freeState τ) r
  fixed : ∀ x a, Far s x a →
    entry τ x [a] [] [] ≤ C * amplitude (XY.freeState τ) (r/4)^2
  mixed : ∀ x a b c, [x,a,b,c].Pairwise (Far s) →
    entry τ x [a] [b] [c] ≤ C * amplitude (XY.freeState τ) (r/4)^2 * axial (XY.freeState τ) r
  twice : ∀ x a c b d, [x,a,c,b,d].Pairwise (Far s) →
    entry τ x [a,c] [b,d] [] ≤ C * amplitude (XY.freeState τ) (r/4)^3 * axial (XY.freeState τ) r
  outer : ∀ x a b u v, [x,a,b].Pairwise (Far s) →
    (∀ t ∈ [x,a,b], Far s u t) → (∀ t ∈ [x,a,b], Far s v t) →
    entry τ x [] [b] [a,u,v] ≤ C * amplitude (XY.freeState τ) (r/4) * axial (XY.freeState τ) r *
      (axial (XY.freeState τ) r + twoPoint (XY.freeState τ) (u-v))

private theorem active (τ : Length.Band) : Return.Active (XY.freeState τ) := Return.Active.band τ

private theorem replace {x a b u : Site} :
    entry τ x [] [b] [a,u,u] = entry τ x [u] [b] [a] := by
  apply congrArg (Dipole.corr (XY.freeState τ))
  simp only [leftWord, Bridge.Arm.labels_cons, Bridge.Arm.labels_nil]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_one]
  abel

theorem rates :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ C ≥ (1:ℝ), ∀ (τ : Length.Band) {r s : ℕ}, 0 < r → (k+2)*r ≤ s → Rates τ r s C := by
  obtain ⟨k,hk,C,hC,h⟩ := Current.Twist.Row.Label.Production.Reflection.uniform 3 4
  refine ⟨k,hk,729*C,by linarith only [hC],?_⟩
  intro τ r s hr hs
  have hτ := active τ
  let B := amplitude (XY.freeState τ) (r/4)
  have hB : 0 < B := (Return.Active.band τ).amplitude_pos _
  have hA := hτ.axial_pos r
  have hC₀ : 0 < C := by linarith only [hC]
  have h₂ : 2*r ≤ s := (Nat.mul_le_mul_right _ (by omega : 2 ≤ k+2)).trans hs
  have he := h hτ hr hs (le_refl B) (le_refl (axial (XY.freeState τ) r))
  have mixed (x a b c : Site) (ho : [x,a,b,c].Pairwise (Far s)) :
      entry τ x [a] [b] [c] ≤ 729*C * B^2 * axial (XY.freeState τ) r := by
    have hu := he [x] [a] [b] [c] [b,c] [] (by simp) (by simp)
      (by simp) ho (by simp) (by rfl) (by simp) (by simp)
    simp [Return.Label.rate_sq hτ] at hu
    unfold entry
    linarith only [hu,show 0 ≤ C * B^2 * axial (XY.freeState τ) r by positivity]
  refine ⟨?_,?_,mixed,?_,?_⟩
  · intro x a b ho
    have hu := he [x] [] [] [a,b] [a,b] [] (by simp) (by simp)
      (by simp) ho (by simp) (by rfl) (by simp) (by simp)
    simp [Return.Label.rate_sq hτ] at hu
    change Dipole.corr (XY.freeState τ) _ ≤ 729*C*B*axial (XY.freeState τ) r
    linarith only [hu,show 0 ≤ C*B*axial (XY.freeState τ) r by positivity]
  · intro x a ha
    have hu := he [x] [a] [] [] [] [] (by simp) (by simp)
      (by simp) (by simpa using ha) (by simp) (by rfl) (by simp) (by simp)
    simp at hu
    change Dipole.corr (XY.freeState τ) _ ≤ 729*C*B^2
    linarith only [hu,show 0 ≤ C*B^2 by positivity]
  · intro x a c b d ho
    have hu := he [x] [a,c] [b,d] [] [b,d] [] (by simp) (by simp)
      (by simp) ho (by simp) (by rfl) (by simp) (by simp)
    simp [Return.Label.rate_sq hτ] at hu
    change Dipole.corr (XY.freeState τ) _ ≤ 729*C*B^3*axial (XY.freeState τ) r
    linarith only [hu]
  intro x a b u v ho hu hv
  have hu' : [x,b,a].Pairwise (Far s) :=
    ((List.Perm.swap b a []).cons x).pairwise ho Far.symm
  by_cases huv : u = v
  · subst v
    have hu₀ : [u,x,a,b].Pairwise (Far s) := List.pairwise_cons.mpr ⟨hu,ho⟩
    have ht : [x,u,b,a].Pairwise (Far s) :=
      ((List.Perm.swap x u [a,b]).trans (((List.Perm.swap b a []).cons u).cons x)).pairwise
        hu₀ Far.symm
    rw [replace,sub_self,show twoPoint (XY.freeState τ) 0 = 1 from spinTwoPoint_zero (XY.freeState τ)]
    refine (mixed x u b a ht).trans ?_
    have hb : B ≤ axial (XY.freeState τ) r + 1 :=
      (Ratio.amplitude_le_one (in_band τ.property).1.le _).trans (le_add_of_nonneg_left hA.le)
    exact le_trans (le_of_eq (show 729*C*B^2*axial (XY.freeState τ) r = 729*C*B*axial (XY.freeState τ) r*B by ring))
      (mul_le_mul_of_nonneg_left hb (by positivity))
  let W := axial (XY.freeState τ) r + twoPoint (XY.freeState τ) (u-v)
  have hw : axial (XY.freeState τ) r ≤ W := le_add_of_nonneg_right (hτ.twoPoint_nonneg _)
  have hW := hA.trans_le hw
  have hh : ∀ i ∈ [u,v], ∀ j ∈ [u,v], i ≠ j → twoPoint (XY.freeState τ) (i-j) ≤ W := by
    have h₀ : twoPoint (XY.freeState τ) (u-v) ≤ W := le_add_of_nonneg_left hA.le
    have h₁ : twoPoint (XY.freeState τ) (v-u) ≤ W := by rwa [← neg_sub u v,hτ.twoPoint_neg]
    simp [h₀,h₁]
  have hp : ([b]++[a,u,v]).Perm ([u,v]++[b,a]) :=
    (List.perm_append_comm (l₁ := [b,a]) (l₂ := [u,v]))
  have hf : ∀ i ∈ [u,v], ∀ t ∈ [x]++[]++[b,a], Far (2*r) i t := by
    intro i hi t ht
    have ht' : t ∈ [x,a,b] := by simpa [or_comm,or_left_comm,or_assoc] using ht
    rcases List.mem_cons.mp hi with rfl|hi
    · exact (hu _ ht').mono h₂
    exact (List.mem_singleton.mp hi).symm ▸ (hv _ ht').mono h₂
  have hb := h hτ hr hs (le_refl B) hw [x] [] [b] [a,u,v] [b,a] [u,v]
    (by simp) (by simp) (by simp) hu' (by simp [huv]) hp hf hh
  simp [Return.Label.rate_sq hτ,Real.sq_sqrt hW.le] at hb
  change Dipole.corr (XY.freeState τ) _ ≤ 729*C * B * axial (XY.freeState τ) r * W
  linarith only [hb,show 0 ≤ C*B*axial (XY.freeState τ) r*W by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Price
end
