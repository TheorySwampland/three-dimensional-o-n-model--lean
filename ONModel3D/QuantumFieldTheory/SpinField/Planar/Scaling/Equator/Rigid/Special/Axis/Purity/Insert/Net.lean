module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Swap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost of exchanging a boxed insertion with a bounded operator in
a local algebra is proportional to the norm of the operator. Only its action
on two vectors is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "N" => localNet hν (nested_le U hW) ht
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) ht ((a:ℂ)*Complex.I))

/-- Uniform exchange for an entire local algebra on one side of a coordinate plane. -/
theorem swap_net (hB : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ a s c δ L Q₁ Q₂ : ℝ) (X : Point U t ρ)
      (D : Set ℂ), 0 ≤ ρ → 32*ρ < s → ρ+s < δ → 64*δ < a → 64*δ < c → 16*δ < L →
      0 ≤ Q₁ → 0 ≤ Q₂ → X.Moving s δ Q₁ Q₂ → IsOpen D → Bornology.IsBounded D →
      ((∀ y ∈ D, L ≤ y.re) ∨ (∀ y ∈ D, y.re ≤ -L) ∨ (∀ y ∈ D, L ≤ y.im) ∨ ∀ y ∈ D, y.im ≤ -L) →
      ∀ B ∈ N D, ‖X.op hν hW ht (a+s) s * B * κ c - κ a * B * X.op hν hW ht s (s+c)‖ ≤
        C*(Q₁ + (5*s/a + 5*s/c)*Q₂)*‖B‖ := by
  classical
  obtain ⟨C,hC,h⟩ := swap_bound hν hW ht hB
  refine ⟨2*C,by positivity,?_⟩
  intro ρ a s c δ L Q₁ Q₂ X D hρ hs hδ ha hc hL h₁ h₂ hX hD hb hd B hB
  have hs₀ : 0 < s := by linarith only [hs,hρ]
  have ha₀ : 0 < a := by linarith only [hρ,hs₀,hδ,ha]
  have hc₀ : 0 < c := by linarith only [hρ,hs₀,hδ,hc]
  obtain ⟨E,j,side,hE,hP⟩ := rect_beyond hb hd (nested U W) t
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let P := X.op hν hW ht (a+s) s
  let T := X.op hν hW ht s (s+c)
  let F : (H →L[ℂ] H) →ₗ[ℂ] H :=
    { toFun := fun A => P (A (κ c x)) - κ a (A (T x))
      map_add' := fun A B => by simp only [add_apply,map_add]; abel
      map_smul' := fun z A => by simp only [RingHom.id_apply,smul_apply,map_smul,smul_sub] }
  let Q := Q₁ + (5*s/a + 5*s/c)*Q₂
  have hunit (A : H →L[ℂ] H) (hA : A ∈ N D) (hu : A ∈ unitary (H →L[ℂ] H)) :
      ‖F A‖ ≤ C*1*Q*‖x‖ := by
    obtain ⟨Y,hY,hK,he⟩ := unitary_observe hν hW ht hD hA hu {κ c x,T x}
    have hv := h _ _ _ _ _ _ _ _ _ X j side E _ Y hρ hs hδ ha hc hL one_pos h₁ h₂ hX hE hP hY hK
    have hy := ContinuousLinearMap.le_of_opNorm_le _ hv x
    change ‖P (observe hν (nested_le U hW) ht Y (κ c x)) -
      κ a (observe hν (nested_le U hW) ht Y (T x))‖ ≤ _ at hy
    rw [he (κ c x) (by simp),he (T x) (by simp)] at hy
    exact hy
  refine (unitary_bound F hunit hB).trans_eq ?_
  unfold Q
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
