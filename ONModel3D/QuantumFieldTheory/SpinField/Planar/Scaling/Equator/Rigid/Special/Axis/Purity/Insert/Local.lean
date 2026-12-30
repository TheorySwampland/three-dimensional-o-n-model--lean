module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bounded
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The physical stress tensor commutes at the boundary with every local
observable in a distant coordinate half plane. The estimate is linear in the
time separation and uniform over operators in its unit ball. -/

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

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))
local notation "N" => localNet hν (nested_le U hW) g.tends

namespace Column

private theorem short (k : Fin 3) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Set ℂ, IsOpen D → Bornology.IsBounded D →
      ((∀ y ∈ D, L ≤ y.re) ∨ (∀ y ∈ D, y.re ≤ -L) ∨ (∀ y ∈ D, L ≤ y.im) ∨ ∀ y ∈ D, y.im ≤ -L) →
      ∀ B ∈ N D, ∀ a ≥ L, ∀ c ≥ L, ∀ s ∈ Set.Ioo (0:ℝ) (L/8192),
        ‖X.value hW k (a+s) s * B * κ c - κ a * B * X.value hW k s (s+c)‖ ≤ C*s*‖B‖ := by
  obtain ⟨C,hC,h⟩ := swap_net hν hW g.tends Current.bounded_twist
  obtain ⟨A,Q,hA,hQ,hm⟩ := X.moving (show 0 < L/128 by positivity)
  refine ⟨C*(A+10/L*Q),by positivity,fun D hD hb hd B hB a ha c hc s hs => ?_⟩
  have ha' := hL.trans_le ha
  have hc' := hL.trans_le hc
  have h₁ := ((X.converges hW k (add_pos ha' hs.1) hs.1).mul_const B).mul_const (κ c)
  have h₂ := (X.converges hW k hs.1 (add_pos hs.1 hc')).const_mul (κ a * B)
  refine le_of_tendsto (h₁.sub h₂).norm ?_
  have hs' : s < L/128/64 := by linarith only [hs.2]
  have hs₀ := hs.1
  filter_upwards [Ioo_mem_nhdsGT (show 0 < s/128 by positivity),hm k hs₀ hs'] with e he he'
  have he₀ := he.1
  have he₁ : 32*(3*e) < s := by linarith only [he.2,hs₀]
  have h₃ : 16*(3*e) < s := by linarith only [he₁,he₀]
  rw [X.approx_point hW k he₀ (by linarith only [h₃,ha']) h₃,
    X.approx_point hW k he₀ h₃ (by linarith only [h₃,hc'])]
  refine (h _ a s c (L/128) L (A*s) Q _ D (by positivity) he₁
    (by linarith only [he₁,hs',hs₀]) (by linarith only [ha,hL]) (by linarith only [hc,hL])
    (by linarith only [hL]) (by positivity) hQ.le (he' he₀) hD hb hd B hB).trans ?_
  calc
    _ ≤ C*(A*s + (5*s/L + 5*s/L)*Q)*‖B‖ := by gcongr
    _ = C*(A+10/L*Q)*s*‖B‖ := by ring

private theorem long (k : Fin 3) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : H →L[ℂ] H, ∀ a ≥ R, ∀ c ≥ R, ∀ s ≥ R,
      ‖X.value hW k (a+s) s * B * κ c - κ a * B * X.value hW k s (s+c)‖ ≤ C*s*‖B‖ := by
  obtain ⟨C,hC,h⟩ := X.norm_bound hW
  let A := C*R^(-(3:ℝ))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(2*A)/R,by positivity,fun B a ha c hc s hs => ?_⟩
  have hκ (z : ℝ) (hz : R ≤ z) : ‖κ z‖ ≤ 1 :=
    time_norm hν (nested_le U hW) g.tends (by simpa using hR.le.trans hz)
  have h₁ : ‖X.value hW k (a+s) s‖ ≤ A := h k hR (by linarith only [ha,hs,hR]) hs
  have h₂ : ‖X.value hW k s (s+c)‖ ≤ A := h k hR hs (by linarith only [hc,hs,hR])
  have h₃ : 2*A ≤ 2*A/R*s := by
    have := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*A/R by positivity)
    rwa [div_mul_cancel₀ _ hR.ne'] at this
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ A*‖B‖*1 + 1*‖B‖*A := by
      refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
      · exact mul_le_mul ((norm_mul_le _ _).trans (by gcongr)) (hκ c hc) (norm_nonneg _) (by positivity)
      · exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (hκ a ha) (norm_nonneg _))) h₂
          (norm_nonneg _) (by positivity)
    _ = 2*A*‖B‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)

end Column

theorem germ_exchange (k : Fin 3) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Set ℂ, IsOpen D → Bornology.IsBounded D →
      ((∀ y ∈ D, L ≤ y.re) ∨ (∀ y ∈ D, y.re ≤ -L) ∨ (∀ y ∈ D, L ≤ y.im) ∨ ∀ y ∈ D, y.im ≤ -L) →
      ∀ B ∈ N D, ∀ a ≥ L, ∀ c ≥ L, ∀ s ∈ Set.Ioc (0:ℝ) L,
        ‖(germ hW X).op k (a+s) s * B * κ c - κ a * B * (germ hW X).op k s (s+c)‖ ≤ C*s*‖B‖ := by
  obtain ⟨A,hA,h₁⟩ := X.short hW k hL
  obtain ⟨B,hB,h₂⟩ := X.long hW k (show 0 < L/8192 by positivity)
  refine ⟨max A B,le_max_of_le_left hA,fun D hD hb hd Y hY a ha c hc s hs => ?_⟩
  rw [germ_op,germ_op,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← smul_sub,norm_smul,phase_norm,one_mul]
  have hs₀ := hs.1
  rcases lt_or_ge s (L/8192) with h | h
  · exact (h₁ D hD hb hd Y hY a ha c hc s ⟨hs₀,h⟩).trans (by gcongr; exact le_max_left _ _)
  · exact (h₂ Y a (by linarith only [ha,hL]) c (by linarith only [hc,hL]) s h).trans
      (by gcongr; exact le_max_right _ _)

/-- Locality for the net restricted to coordinate half planes. -/
theorem germ_local : (germ hW X).Local (Radial.sided N) :=
  Radial.bounded_side_local hν (nested_le U hW) g.tends _ (germ_exchange hW X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
