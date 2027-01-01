module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Emit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Take the norm bound of the actual inverse Gram matrix and the
actual exterior operator in one neighborhood. This also pays the
feedback of each auxiliary stream. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow Network.Flow.Slot Calibration.High
open BoundedContinuousFunction
open scoped Ring

namespace Stream

open Critical
open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "τ" => (X.m.a*X.F.ratio.val^3)

set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Acceleration Acceleration.Shift

local notation "L" => low Q Δ p
local notation "B" => X.F.ratio.val
variable {j n : ℕ} {v : Table.Map X.F.Tone}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Fees (v : W) (C : ℝ) : Prop where
  unit : 1 ≤ C
  gram : ‖(X.gram v)⁻¹ʳ‖ ≤ C
  exterior : ‖exterior X.F X.h X.o v‖ ≤ C

theorem fees : ∃ C : ℝ, ∀ᶠ v in 𝓝 X.base, Fees X v C := by
  have ht : IsUnit (X.gram X.base) := X.gram_base.symm ▸ X.m.control.unit
  obtain ⟨u,hu⟩ := ht
  have hi : AnalyticAt ℝ Ring.inverse (X.gram X.base) := hu ▸ analyticAt_inverse u
  have hg := (hi.comp X.gram_analytic).continuousAt.tendsto.norm
  have he := (exterior_analytic X.F X.h X.o X.base).continuousAt.tendsto.norm
  let C := 1 + ‖(X.gram X.base)⁻¹ʳ‖ + ‖exterior X.F X.h X.o X.base‖
  have h₀ : 1 ≤ C := by
    unfold C
    linarith only [norm_nonneg (X.gram X.base)⁻¹ʳ,norm_nonneg (exterior X.F X.h X.o X.base)]
  have h₁ : ‖(X.gram X.base)⁻¹ʳ‖ < C := by
    unfold C
    linarith only [norm_nonneg (exterior X.F X.h X.o X.base)]
  have h₂ : ‖exterior X.F X.h X.o X.base‖ < C := by
    unfold C
    linarith only [norm_nonneg (X.gram X.base)⁻¹ʳ]
  refine ⟨C,?_⟩
  filter_upwards [hg.eventually_le_const h₁,he.eventually_le_const h₂] with v hv hv'
  exact ⟨h₀,hv,hv'⟩

variable {C R A : ℝ}

theorem fee {v : W} (hf : Fees X v C) (x : E) (b : Line V)
    (hx : τ^j * ‖X.arc j v x + arc X j v b‖ ≤ A) (hb : ‖b‖ ≤ R) :
    ‖feedback X v j (x,b)‖ ≤ C * (R+C*A) := by
  have hτ := mul_pos X.m.positive X.h.radius
  have hc := zero_le_one.trans hf.unit
  rw [feedback_apply]
  refine (((X.gram v)⁻¹ʳ).le_of_opNorm_le hf.gram _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ((b.norm_coe_le_norm _).trans hb) ?_)) hc)
  refine ((exterior X.F X.h X.o v).le_of_opNorm_le hf.exterior _).trans
    (mul_le_mul_of_nonneg_left ?_ hc)
  rwa [norm_smul_of_nonneg (pow_pos hτ _).le]

theorem emit_bound (P : ℕ → (κ → ℝ) →L[ℝ] G) {v : W} {K D : ℝ} (h : ∑ j ∈ range n, ‖P j‖ ≤ D)
    (x : E) (b : Line V)
    (hv : ∀ j ≤ n, ‖feedback X v j (x,b)‖ ≤ K) :
    ‖emit X P v n (x,b)‖ ≤ (τ⁻¹)^(n+1) * (D*K) := by
  have hτ := mul_pos X.m.positive X.h.radius
  have hk := (norm_nonneg _).trans (hv n le_rfl)
  rw [emit,_root_.smul_apply,_root_.sum_apply,norm_smul_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hk)
  rw [Finset.sum_mul]
  exact sum_le_sum fun j _ => (P j).le_opNorm_of_le (hv _ (Nat.sub_le _ _))

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
