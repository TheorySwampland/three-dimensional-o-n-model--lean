module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Net
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute bounds for both products in a separated half-plane,
uniform in the intervening heat parameter. -/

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

namespace Rotation

theorem observe_bound (hB : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ a s c δ L K Q₁ Q₂ : ℝ) (X : Point U t ρ)
      (j : Fin 2) (side : Bool) (D : Set ℂ) (P : Patch) (Y : operators Wave.Layer),
      0 ≤ ρ → 32*ρ < s → ρ+s < δ → 64*δ < a → 64*δ < c → 16*δ < L → 0 < K → 0 ≤ Q₁ → 0 ≤ Q₂ →
      X.Moving s δ Q₁ Q₂ → Beyond L D j side → InRect (nested U W) t D P →
      Wave.On (nested U W) P Y → (∀ p, ‖Y.val p‖ ≤ K) →
      ‖κ a * observe hν (nested_le U hW) ht Y * X.op hν hW ht s c‖ ≤ C*K*(Q₁+Q₂) ∧
      ‖X.op hν hW ht a s * observe hν (nested_le U hW) ht Y * κ c‖ ≤ C*K*(Q₁+Q₂) := by
  obtain ⟨C,hC,h⟩ := order hν hB hW
  refine ⟨C,hC,?_⟩
  intro ρ a s c δ L K Q₁ Q₂ X j side D P Y hρ hs hδ ha hc hL hK h₁ h₂ hX hD hP hY hYK
  have hs₀ : 0 < s := by linarith only [hs,hρ]
  have hδ₀ : 0 ≤ δ := by linarith only [hs₀,hρ,hδ]
  have ha₀ : 0 < a := by linarith only [ha,hδ₀]
  have hc₀ : 0 < c := by linarith only [hc,hδ₀]
  have hs₁ : 16*ρ < s := by linarith only [hs,hρ]

  have ha₁ : 16*ρ < a := by linarith only [ha,hδ,hρ,hs₀]
  have hc₁ : 16*ρ < c := by linarith only [hc,hδ,hρ,hs₀]
  have hT := (X.tame hν hB ht hρ ha₁ hs₁).mul (lattice_tame (W := W) Y)
  have hS := (lattice_tame (W := W) Y).mul (X.tame hν hB ht hρ hs₁ hc₁)
  rw [mul_assoc (κ a),← X.op_observe hν hW ht hB hρ ha₁ hs hP.framed hY,
    ← X.observe_op hν hW ht hB hρ hs hc₁ hP.framed hY,
    ← limit_heat hν hW ht hT hc₀,← heat_limit hν hW ht hS ha₀]
  have hcost : ∀ᶠ i in U,
      ‖step hν ^ count t a i * (lattice ν W Y i * X.row hν s c i)‖ ≤ C*K*(Q₁+Q₂) ∧
      ‖X.row hν a s i * lattice ν W Y i * step hν ^ count t c i‖ ≤ C*K*(Q₁+Q₂) := by
    filter_upwards [X.gap ht hρ (show ρ < s by linarith only [hs,hρ]) 3,X.size,
      rows_beyond hW hD hP hY,hX] with i hi hi' hb hq
    obtain ⟨B,hYB,hB'⟩ := hb
    obtain ⟨hl,he⟩ := h _ _ _ _ _ j.succ (front t L side i) side hi
      (X.gap_inside hs₀.le hδ i hi') (wall_outer t hδ₀ ha i) (wall_outer t hδ₀ hc i)
      (Fin.succ_ne_zero j) (wall_front t hδ₀ hL side i)
      (X.read i) (X.bounded i) (X.depends i) i B Y K hK hYB hYK hB'
    rw [← mul_assoc (sandwich hν (X.bounded i) _ _) (Edge.rowWeak ν W i Y)] at he
    exact ⟨hl.trans (mul_le_mul_of_nonneg_left (hq.2.trans (le_add_of_nonneg_left h₁)) (by positivity)),
      he.trans (mul_le_mul_of_nonneg_left (add_le_add hq.1 hq.2) (by positivity))⟩
  exact ⟨limit_norm hν hW ht (by positivity) (hcost.mono fun _ h => h.1),
    limit_norm hν hW ht (by positivity) (hcost.mono fun _ h => h.2)⟩

theorem net_bound (hB : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ a s c δ L Q₁ Q₂ : ℝ) (X : Point U t ρ)
      (D : Set ℂ), 0 ≤ ρ → 32*ρ < s → ρ+s < δ → 64*δ < a → 64*δ < c → 16*δ < L →
      0 ≤ Q₁ → 0 ≤ Q₂ → X.Moving s δ Q₁ Q₂ → IsOpen D → Bornology.IsBounded D →
      ((∀ y ∈ D, L ≤ y.re) ∨ (∀ y ∈ D, y.re ≤ -L) ∨ (∀ y ∈ D, L ≤ y.im) ∨ ∀ y ∈ D, y.im ≤ -L) →
      ∀ B ∈ N D,
        ‖κ a * B * X.op hν hW ht s c‖ ≤ 2*C*(Q₁+Q₂)*‖B‖ ∧
        ‖X.op hν hW ht a s * B * κ c‖ ≤ 2*C*(Q₁+Q₂)*‖B‖ := by
  classical
  obtain ⟨C,hC,h⟩ := observe_bound hν hW ht hB
  refine ⟨C,hC,?_⟩
  intro ρ a s c δ L Q₁ Q₂ X D hρ hs hδ ha hc hL h₁ h₂ hX hD hb hd B hB
  obtain ⟨E,j,side,hE,hP⟩ := rect_beyond hb hd (nested U W) t
  have aux (P T : H →L[ℂ] H)
      (hh : ∀ Y : operators Wave.Layer, Wave.On (nested U W) (portion t D) Y →
        (∀ p, ‖Y.val p‖ ≤ 1) → ‖P * observe hν (nested_le U hW) ht Y * T‖ ≤ C*1*(Q₁+Q₂)) :
      ‖P * B * T‖ ≤ 2*C*(Q₁+Q₂)*‖B‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    let F : (H →L[ℂ] H) →ₗ[ℂ] H :=
      { toFun := fun A => P (A (T x))
        map_add' := fun A B => by simp only [add_apply,map_add]
        map_smul' := fun z A => by simp only [RingHom.id_apply,smul_apply,map_smul] }
    have hunit (A : H →L[ℂ] H) (hA : A ∈ N D) (hu : A ∈ unitary (H →L[ℂ] H)) :
        ‖F A‖ ≤ C*1*(Q₁+Q₂)*‖x‖ := by
      obtain ⟨Y,hY,hK,he⟩ := unitary_observe hν hW ht hD hA hu {T x}
      have hy := ContinuousLinearMap.le_of_opNorm_le _ (hh Y hY hK) x
      change ‖P (observe hν (nested_le U hW) ht Y (T x))‖ ≤ _ at hy
      rw [he (T x) (by simp)] at hy
      exact hy
    refine (unitary_bound F hunit hB).trans_eq ?_
    ring
  constructor
  · refine aux _ _ fun Y hY hK => ?_
    exact (h _ _ _ _ _ _ _ _ _ X j side E _ Y hρ hs hδ ha hc hL one_pos h₁ h₂ hX hE hP hY hK).1
  · refine aux _ _ fun Y hY hK => ?_
    exact (h _ _ _ _ _ _ _ _ _ X j side E _ Y hρ hs hδ ha hc hL one_pos h₁ h₂ hX hE hP hY hK).2

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
