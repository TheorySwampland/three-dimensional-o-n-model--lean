module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Lower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A nonnegative weighted magnetic window has a strictly positive
response. The same estimate applies to the normalization probe and
the sharp cell average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics PhaseDiagram
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian (betaChi)
open Scaling.Thermal.Dose (arm)
open scoped InnerProductSpace
local notation "Ω" => SpinConfiguration 2

def field (S : Finset Site) (w : Site → ℝ) (σ : Ω) : SpinSpace 2 :=
  ∑ x ∈ S, w x • (σ x).val

def magnetic (S : Finset Site) (w : Site → ℝ) (j : Fin 2) (σ : Ω) :=
  field S w σ j

theorem continuous_field (S : Finset Site) (w : Site → ℝ) : Continuous (field S w) :=
  continuous_finsetSum S fun x _ => (continuous_spin 2 x).const_smul (w x)

theorem covariant_field (S : Finset Site) (w : Site → ℝ) : Covariant (field S w) := by
  intro U σ
  rw [field,field,map_sum]
  exact Finset.sum_congr rfl fun x _ => (map_smul U _ _).symm

theorem magnetic_apply (S : Finset Site) (w : Site → ℝ) (j : Fin 2) (σ : Ω) :
    magnetic S w j σ = ∑ x ∈ S, w x * (σ x).val j := by
  change EuclideanSpace.proj j (field S w σ) = _
  erw [field,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  erw [map_smul,smul_eq_mul]
  rfl

theorem VectorTest.magnetic (S : Finset Site) (w : Site → ℝ) :
    VectorTest S (Match.magnetic S w) where
  toColors := Colors.of_covariant (covariant_field S w)
  continuous j := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_field S w)
  support j := by
    intro σ τ h
    rw [magnetic_apply,magnetic_apply]
    exact Finset.sum_congr rfl fun x hx => by rw [h x hx]

theorem magnetic_response (S D : Finset Site) (w : Site → ℝ) :
    response betaChi D (magnetic S w) = ∑ x ∈ S, w x * arm betaChi D x := by
  have ht : response betaChi D (magnetic S w) = alignedMean betaChi D (field S w) :=
    (entry_eq betaChi D (continuous_field S w) (covariant_field S w) 0 0).trans
      (ite_eq_left rfl)
  have hi (x : Site) : Integrable (fun σ : Ω => w x * ⟪(σ x).val,XY.axis.val⟫_ℝ)
      (XY.plusLaw betaChi D).toMeasure :=
    (((continuous_spin 2 x).inner continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  rw [ht,alignedMean]
  simp_rw [field,real_inner_comm _ XY.axis.val,sum_inner,real_inner_smul_left]
  rw [integral_finsetSum _ fun x _ => hi x]
  simp_rw [integral_const_mul]
  rfl

variable {ν : State} {o : Site} {S : Finset Site} {w : Site → ℝ}
    {α C a : ℝ} {l d : ℕ}

theorem magnetic_lower (h : Growth ν α C) (hd : 1 ≤ d)
    (hs : S ⊆ move o (box d)) (hw : ∀ x ∈ S, 0 ≤ w x)
    (ha : 0 ≤ a) (hv : a / leg ν l ≤ ∑ x ∈ S, w x) :
    a / (64*C) * (leg ν d / leg ν l) ≤
      response betaChi (move o (box d)) (magnetic S w) := by
  have hc := h.constant_pos
  have hl := leg_pos h.free l
  have hu := leg_pos h.free (8*d)
  rw [magnetic_response]
  calc
    _ = a / leg ν l * (leg ν d / (32*C) / 2) := by field_simp; ring
    _ ≤ (∑ x ∈ S, w x) * (leg ν (8*d) / 2) := by
      have he : leg ν d / (32*C) ≤ leg ν (8*d) :=
        (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact eight_leg h hd)
      exact mul_le_mul hv (div_le_div_of_nonneg_right he (by norm_num))
        (by have := leg_pos h.free d; positivity)
        ((by positivity : 0 ≤ a / leg ν l).trans hv)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (arm_lower h.free o hd (hs hx)) (hw x hx)

theorem constant_magnetic (S : Finset Site) (a : ℝ) :
    magnetic S (fun _ => a / S.card) = fun i σ => reading S a σ i := by
  funext i σ
  rw [magnetic_apply,reading_apply,Finset.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
