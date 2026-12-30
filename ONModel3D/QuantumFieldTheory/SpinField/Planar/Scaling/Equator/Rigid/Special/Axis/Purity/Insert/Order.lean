module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Genuine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two orders of a reading and a distant physical reading, with heat on
the outer sides. The planes of the two orders differ by twice the time
between the readings, so the heat contributes a term of the same order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole step step_norm step_positive rowOn)
open Equator.Plane.Bridge (Config)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

local notation "evolve" => Equator.Loop.Time.Light.Plane.forward

variable {ν : ProbabilityMeasure Config}

private theorem mul_bound {A B : Whole ν →L[ℂ] Whole ν} {p q : ℝ} (hA : ‖A‖ ≤ p) (hB : ‖B‖ ≤ q) :
    ‖A * B‖ ≤ p * q :=
  (ContinuousLinearMap.opNorm_comp_le A B).trans
    (mul_le_mul hA hB (norm_nonneg B) ((norm_nonneg A).trans hA))

private theorem half_div {k n : ℕ} (hk : 0 < k) {m : ℕ} (hm : k ≤ 2*(m+1)) :
    (n:ℝ) / (m+1) ≤ 2*n/k := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hm' : (k:ℝ) ≤ 2*(m+1) := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by positivity) hk']
  nlinarith only [hm',Nat.cast_nonneg (α := ℝ) n]

/-- Change of the evolution before an operator that starts with much of it. -/
private theorem early_change (hν : IsFreeBoundaryState betaChi ν) {A B : Whole ν →L[ℂ] Whole ν}
    {h n : ℕ} {q : ℝ} (hA : A = step hν ^ h * B) (hB : ‖B‖ ≤ q) :
    ‖step hν ^ n * A - A‖ ≤ n/(h+1) * q := by
  have he : step hν ^ n * A - A = (step hν ^ (h+n) - step hν ^ h) * B := by
    rw [hA,← mul_assoc,← pow_add,add_comm n h]
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [sub_apply,mul_apply_eq_comp]
  rw [he]
  refine mul_bound ?_ hB
  exact le_of_eq_of_le (norm_sub_rev (step hν ^ (h+n)) (step hν ^ h))
    (power_change (step_positive hν) (step_norm hν) h n)

private theorem late_change (hν : IsFreeBoundaryState betaChi ν) {A B : Whole ν →L[ℂ] Whole ν}
    {h n : ℕ} {q : ℝ} (hA : A = B * step hν ^ h) (hB : ‖B‖ ≤ q) :
    ‖A - A * step hν ^ n‖ ≤ q * (n/(h+1)) := by
  have he : A - A * step hν ^ n = B * (step hν ^ h - step hν ^ (h+n)) := by
    rw [hA,mul_assoc,← pow_add]
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [sub_apply,mul_apply_eq_comp,map_sub]
  rw [he]
  exact mul_bound hB (power_change (step_positive hν) (step_norm hν) h n)

variable {W : Ultrafilter (ℕ × ℕ)}

theorem order_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r R a s c u v : ℕ) (j : Fin 3) (m : ℤ) (side : Bool),
      r + 3 ≤ 2*s → r + 2*s ≤ R → 32*R ≤ a → 32*R ≤ c → a+s ≤ u → u ≤ a+s+1 → s+c ≤ v → v ≤ s+c+1 →
      j ≠ 0 → 16*(R:ℤ) ≤ (if side then m else -m) →
      ∀ (F : Observable) (hF : IsBoundedObservable F), DependsOn F (box r : Set Site) →
      ∀ (i : ℕ) (B : Finset UniqueCFT.Entropy.Sweep.Site) (X : Ultra.operators Wave.Layer) (K : ℝ),
        0 < K → rowOn W X i B → (∀ p, ‖X.val p‖ ≤ K) →
        (∀ x ∈ B, if side then m + 1 ≤ Equator.Plane.place x j else Equator.Plane.place x j ≤ m - 1) →
        ‖sandwich hν hF (2*u) (2*s) * (Edge.rowWeak ν W i X * step hν ^ c) -
          step hν ^ a * (Edge.rowWeak ν W i X * sandwich hν hF (2*s) (2*v))‖ ≤
            C * K * (prediction (below F (2*s) - above F (2*s)) R +
              ((4*s+2)/a + (4*s+2)/c) * prediction (above F (2*s)) R) := by
  obtain ⟨C,hC,h⟩ := genuine_exchange hν ht hW
  refine ⟨C,hC,?_⟩
  intro r R a s c u v j m side hs hR ha hc hu hu' hv hv' hj hm F hF hd i B X K hK hX hXK hB
  let G := Edge.rowWeak ν W i X
  let p₁ := prediction (below F (2*s) - above F (2*s)) R
  let p₂ := prediction (above F (2*s)) R
  have hR₀ : 0 < R := by omega
  have hbox (a' c' : ℕ) (ha' : 16*R ≤ a'+2*s) (hc' : 16*R ≤ c'+2*s) :=
    h r (2*s) R a' c' j m side hs hR (by omega) (by omega) ha' hc' hj hm F hF hd i B X K hK hX hXK hB
  -- the two orders between equal planes
  let L := late hν hF G (2*a-2*s) (2*s) (2*c-2*s)
  let E := early hν hF G (2*a-2*s) (2*s) (2*c-2*s)
  have hEL : ‖E - L‖ ≤ C*K*p₁ := (hbox (2*a-2*s) (2*c-2*s) (by omega) (by omega)).1
  have he : sandwich hν hF (2*u) (2*s) * (G * step hν ^ c) = step hν ^ (u-a+s) * E := by
    have h₁ := sandwich_left hν hF hd (show r ≤ 2*a-2*s by omega) (show r ≤ 2*s by omega) (2*(u-a+s))
    rw [show 2*(u-a+s)+(2*a-2*s) = 2*u by omega,← step_pow] at h₁
    have h₂ : 2*c-2*s+2*s = 2*c := by omega
    simp only [E,early,h₁,h₂,step_pow,mul_assoc]
  have hl : step hν ^ a * (G * sandwich hν hF (2*s) (2*v)) = L * step hν ^ (v-c+s) := by
    have h₁ := sandwich_right hν hF hd (show r ≤ 2*s by omega) (show r ≤ 2*c-2*s by omega) (2*(v-c+s))
    rw [show 2*c-2*s+2*(v-c+s) = 2*v by omega,← step_pow] at h₁
    have h₂ : 2*a-2*s+2*s = 2*a := by omega
    simp only [L,late,h₁,h₂,step_pow,mul_assoc]
  -- evolution splits off on both outer sides
  have hla : L = step hν ^ (a/2) * late hν hF G (2*a-2*s-2*(a/2)) (2*s) (2*c-2*s) := by
    have h₂ : 2*a-2*s+2*s = 2*(a/2) + (2*a-2*s-2*(a/2)+2*s) := by omega
    simp only [L,late]
    rw [h₂,pow_add,step_pow,mul_assoc]
  have hlc : L = late hν hF G (2*a-2*s) (2*s) (2*c-2*s-2*(c/2)) * step hν ^ (c/2) := by
    have h₁ := sandwich_right hν hF hd (show r ≤ 2*s by omega) (show r ≤ 2*c-2*s-2*(c/2) by omega)
      (2*(c/2))
    rw [show 2*c-2*s-2*(c/2)+2*(c/2) = 2*c-2*s by omega,← step_pow] at h₁
    simp only [L,late,h₁,mul_assoc]
  have ba := (hbox (2*a-2*s-2*(a/2)) (2*c-2*s) (by omega) (by omega)).2
  have bc := (hbox (2*a-2*s) (2*c-2*s-2*(c/2)) (by omega) (by omega)).2
  have ca := early_change hν (n := u-a+s) hla ba
  have cc := late_change hν (n := v-c+s) hlc bc
  have hp₂ : 0 ≤ p₂ := by
    change 0 ≤ prediction _ R
    rw [Stress.Fixed.Construction.prediction_wall (above_bounded hF (2*s)).1]
    exact integral_nonneg fun _ => abs_nonneg _
  have hCK : 0 ≤ C*K*p₂ := by positivity
  have hna : ((u-a+s:ℕ):ℝ)/((a/2:ℕ)+1) ≤ (4*s+2)/a := by
    refine (half_div (k := a) (by omega) (by omega)).trans ?_
    have hle : ((u-a+s:ℕ):ℝ) ≤ 2*s+1 := by exact_mod_cast (show u-a+s ≤ 2*s+1 by omega)
    gcongr
    linarith only [hle]
  have hnc : ((v-c+s:ℕ):ℝ)/((c/2:ℕ)+1) ≤ (4*s+2)/c := by
    refine (half_div (k := c) (by omega) (by omega)).trans ?_
    have hle : ((v-c+s:ℕ):ℝ) ≤ 2*s+1 := by exact_mod_cast (show v-c+s ≤ 2*s+1 by omega)
    gcongr
    linarith only [hle]
  have hfirst : ‖step hν ^ (u-a+s) * (E - L)‖ ≤ C*K*p₁ := by
    have hpow : ‖step hν ^ (u-a+s)‖ ≤ 1 := Energy.contract_pow (step_norm hν) _
    exact (mul_bound hpow hEL).trans_eq (one_mul _)
  have hsum : sandwich hν hF (2*u) (2*s) * (G * step hν ^ c) -
      step hν ^ a * (G * sandwich hν hF (2*s) (2*v)) =
      step hν ^ (u-a+s) * (E - L) + (step hν ^ (u-a+s) * L - L) + (L - L * step hν ^ (v-c+s)) := by
    rw [he,hl]
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [sub_apply,add_apply,mul_apply_eq_comp,map_sub]
    abel
  rw [hsum]
  refine (norm_add₃_le (a := step hν ^ (u-a+s) * (E - L)) (b := step hν ^ (u-a+s) * L - L)
    (c := L - L * step hν ^ (v-c+s))).trans ?_
  have h₁ := ca.trans (mul_le_mul_of_nonneg_right hna hCK)
  have h₂ := cc.trans (mul_le_mul_of_nonneg_left hnc hCK)
  refine (add_le_add (add_le_add hfirst h₁) h₂).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
