module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Heat.Whole
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative

/-! Pass signed matrix elements of whole thermal rows to physical representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip

open Filter UniqueCFT.Entropy
open Equator.Loop.Time Equator.Loop.Time.Light
open Ultra Frequency
open Light.Plane (nested_le count speed rowOn tendsto_nested)
open Surface.Plane (Whole step push push_apply embed_vector embed_toWhole toWhole)
open scoped Topology InnerProductSpace

attribute [local irreducible] Surface.Plane.restrict

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
  {t : ℕ → ℝ} {s : ℝ} {X Y : operators Wave.Layer}

set_option maxHeartbeats 1200000 in
/-- A whole-plane signed test passes to the microscopic representatives of the physical vectors
when the local and exterior readings are separated on almost every row. -/
theorem tested_of_whole (b : ℕ → Length.Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop) (hs : 0 < s)
    (hsep : ∀ᶠ i in U, ∃ B : Finset Sweep.Site, rowOn W X i B ∧ Light.Edge.rowOutside W Y i B)
    (h : ∀ (u v : sections (Surface.Plane.family b)) (odd : Bool),
      Frequency.Vanishes (fun i => step (b i)) U (fun i => Real.exp (t i) / 2) s
        (Surface.Plane.Edge.genuine b W X) (Surface.Plane.Edge.genuine b W Y) u v odd) :
    Tested b (nested_le U hW) ht s X Y := by
  have hr : Tendsto (fun i => Real.exp (t i) / 2 * s) U atTop :=
    ((Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two).atTop_mul_const hs
  have hcount : Tendsto (count t s) U atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (n : ℝ))] with i hi
    exact (Nat.le_floor_iff ((Nat.cast_nonneg n).trans hi)).mpr hi
  intro x y
  obtain ⟨u, hu⟩ := vector_surjective U hcount (toWhole b hW ht x)
  obtain ⟨v, hv⟩ := vector_surjective U hcount (toWhole b hW ht y)
  refine ⟨push b u, push b v, ?_, ?_, ?_⟩
  · rw [← embed_vector b (nested_le U hW), hu, embed_toWhole]
  · rw [← embed_vector b (nested_le U hW), hv, embed_toWhole]
  intro odd
  unfold Frequency.Vanishes at h ⊢
  filter_upwards [h u v odd] with κ hκ
  refine tendsto_nested ?_ hκ
  filter_upwards [hsep] with i hi
  obtain ⟨B, hX, hY⟩ := hi
  simpa only [push_apply, speed, Surface.Plane.Edge.genuine_apply] using
    Surface.Plane.Edge.Heat.whole_limit (b i) hW hX hY (u.val i) (v.val i) odd
      (Frequency.order κ (Real.exp (t i) / 2)) (Energy.ticks (Real.exp (t i) / 2) s)

theorem vanishes_of_norm_bound (b : ℕ → Length.Band)
    {U : Ultrafilter ℕ} {r : ℕ → ℝ} (hr : Tendsto r U atTop) {s K : ℝ}
    {X Y : operators (Surface.Plane.family b)}
    (h : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ i in U, ∀ odd : Bool,
      ‖displaced (step (b i)) (X.val i) (Y.val i) odd (order κ (r i)) (Energy.ticks (r i) s)‖ ≤
        K * K * Real.exp (-(order κ (r i) : ℝ))) :
    ∀ (u v : sections (Surface.Plane.family b)) (odd : Bool),
      Vanishes (fun i => step (b i)) U r s X Y u v odd := by
  intro u v odd
  obtain ⟨A, hA⟩ := u.property
  obtain ⟨D, hD⟩ := v.property
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  unfold Vanishes
  filter_upwards [h, self_mem_nhdsWithin] with κ hκ hκpos
  have hdecay : Tendsto (fun i => Real.exp (-(order κ (r i) : ℝ))) U (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp ((order_limit hκpos).comp hr)))
  have hlim : Tendsto (fun i => A * (K * K * Real.exp (-(order κ (r i) : ℝ)) * D)) U (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (((hdecay.const_mul (K * K)).mul_const D).const_mul A)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hκ] with i hi
  let F := displaced (step (b i)) (X.val i) (Y.val i) odd (order κ (r i)) (Energy.ticks (r i) s)
  have hnonneg : 0 ≤ K * K * Real.exp (-(order κ (r i) : ℝ)) :=
    mul_nonneg (mul_self_nonneg K) (Real.exp_pos _).le
  change ‖⟪u.val i, F (v.val i)⟫_ℂ‖ ≤ _
  calc
    _ ≤ ‖u.val i‖ * ‖F (v.val i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u.val i‖ * (‖F‖ * ‖v.val i‖) :=
      mul_le_mul_of_nonneg_left (F.le_opNorm _) (norm_nonneg _)
    _ ≤ _ := mul_le_mul (hA i) (mul_le_mul (hi odd) (hD i) (norm_nonneg _) hnonneg)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip
end
