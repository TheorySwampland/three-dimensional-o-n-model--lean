module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Horizon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Entry

/-! Recover the full finite-row datum from the same duplicated activity and the exact restricted sum on nested cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Filter Finset Network Network.Flow Acceleration
open Slot (Mass)
open Cluster (Scheme)
open Turn
open scoped Classical Topology

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ q T Z R P K W ρ : ℝ}
    {m a N k : ℕ} {η : Wide} (g : Scheme F u r H δ m a)
    (L : Mass F u →L[ℝ] Mass F u)
    (y : ℕ → Bundle.Activity F u r)
    (base : Source A F (r*(1/2+δ)) r H)

local notation "x₀" => (fun i => Bundle.duplicate F u r L (y i))
local notation "U₀" => boxes m N k
local notation "E₀" => (fun i => labels H (U₀ i))
local notation "M₀" => (fun i => U₀ (i+1))

theorem boxed_rows (hT : 1 ≤ T) (hL : ‖L‖ ≤ T)
    (hs : StartAt g q Z (E₀ 0) (y 0) base)
    (ha : ∀ i < N, ∀ Y, Bundle.view F u r (q^2) Y (y (i+1)) =
      ∑ e : ↥(Draw.choices m H (E₀ i) Y), Draw.selected g η q (x₀ i) e) :
    FiniteRows g η q base x₀ E₀ M₀ N T Z := by
  refine ⟨fun _ _ _ hY => (mem_labels.mp hY).2,fun _ _ _ hY => (mem_labels.mp hY).1,
    fun _ hi _ hY => full_labels g.nonneg (child_mem_iff hi) (mem_labels.mp hY).1,hT,?_,?_,?_⟩
  · rw [Bundle.duplicate_apply]
    exact hs
  · intro i _ z
    rw [Bundle.duplicate_apply]
    change ‖L ((y i).1 z)‖ ≤ _
    exact L.le_of_opNorm_le hL _
  intro i hi Y _
  rw [Bundle.duplicate_apply]
  exact ha i hi Y

omit [Fintype A] in
theorem duplicate_price (hT : 1 ≤ T) (hL : ‖L‖ ≤ T) (i : ℕ) :
    ‖x₀ i‖ ≤ T * ‖y i‖ := by
  change ‖Bundle.duplicate F u r L (y i)‖ ≤ _
  rw [Bundle.duplicate_apply,Prod.norm_def]
  exact max_le (le_mul_of_one_le_left (norm_nonneg _) hT)
    ((Bundle.repeatAlong id L).le_of_opNorm_le_of_le
      ((Bundle.repeat_bound id L).trans hL) (norm_fst_le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
