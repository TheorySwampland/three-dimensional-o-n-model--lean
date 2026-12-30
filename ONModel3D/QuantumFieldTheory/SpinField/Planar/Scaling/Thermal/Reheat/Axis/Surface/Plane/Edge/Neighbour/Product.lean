module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Neighbour.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Heat.Sandwich
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Product
import Mathlib.Tactic.Choose

/-! The same sequence of interior digit matrices converges weakly
with every fixed exterior reading. The two product orders both pass to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Plane (rowOn atom)
open Light.Edge (Reduced eventually_row eventually_bits rowOutside rowOutside_dagger
  rowOutside_smooth rowOutside_commute rowOn_dagger chain dagger_chain bound_product
  budget tendsto_budget avoid row_reduced)
open Ultra
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] restrict sampleAtom

variable {W : Ultrafilter (ℕ × ℕ)} {B : Finset Sweep.Site} {i : ℕ}
  {s t : Finset Bit} {X Y : operators Wave.Layer} {K J : ℝ} {d : ℕ}

open Light.Edge (reverse_adjoint)

def Truncates (β : Band) (W : Ultrafilter (ℕ × ℕ)) (i : ℕ)
    (B : Finset Sweep.Site) (K : ℝ) (d : ℕ) (X : operators Wave.Layer)
    (T : Whole β →L[ℂ] Whole β) : Prop :=
  ∃ N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ,
    (∀ q, ‖N q‖ ≤ K) ∧
    (∀ᶠ q in W, Reduced B d (i,q) K (X.val (i,q)) (Light.Edge.Coarse.act (block d B) (N q) (i,q))) ∧
    ∀ x : Whole β, Tendsto (fun q => ‖Light.Edge.Coarse.act (block d B) (N q) (i,q)
      (restrict β (i,q) x) - restrict β (i,q) (T x)‖) W (𝓝 0)

section

variable (β : Band)
  (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
  (hK : ∀ p, ‖X.val p‖ ≤ K)
  {T : ℕ → Whole β →L[ℂ] Whole β}
  (h : ∀ d, Truncates β W i B K d X (T d))

include β hW hK h in
theorem truncated_weak (hT : ∀ d, ‖T d‖ ≤ K) (x y : Whole β) :
    Tendsto (fun d => ⟪x,T d y⟫_ℂ) atTop (𝓝 ⟪x,rowWeak β W i X y⟫_ℂ) := by
  refine Light.Edge.Coarse.weak_of_atoms (XY.freeState β) (rowWeak β W i X) T hT ?_ x y
  intro a z b w
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hl := (tendsto_budget B).const_mul (4*K)
  rw [mul_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [avoid a,avoid b] with d ha hb
  obtain ⟨N,hN,hr,he⟩ := h d
  rw [norm_sub_rev]
  exact single_error β hW hK N hN hr (T d) he z w ha hb

include β hW hK h in
theorem truncated_exterior (hY : rowOutside W Y i B) (z : Row s) (w : Row t) :
    Tendsto (fun d => ⟪atom (XY.freeState β) z,rowWeak β W i Y (T d (atom (XY.freeState β) w))⟫_ℂ) atTop
      (𝓝 ⟪atom (XY.freeState β) z,rowWeak β W i (chain Y X) (atom (XY.freeState β) w)⟫_ℂ) := by
  obtain ⟨J,hJ⟩ := Y.property
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hl := (tendsto_budget B).const_mul (4*K*J)
  rw [mul_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [avoid s,avoid t] with d ha hb
  obtain ⟨N,hN,hr,he⟩ := h d
  rw [norm_sub_rev]
  exact double_error β hW hY hJ hK N hN hr (T d) he z w ha hb

end

theorem truncations (β : Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K) :
    ∃ T : ℕ → Whole β →L[ℂ] Whole β, (∀ d, Fixed β B K (T d)) ∧
      ∀ d, Truncates β W i B K d X (T d) := by
  have he (d : ℕ) : ∃ T, Fixed β B K T ∧ Truncates β W i B K d X T := by
    obtain ⟨N,hN,hr⟩ := row_reduced hW hX hK d
    obtain ⟨M,hM,ha⟩ := Coarse.vary β i hW N hN
    exact ⟨digit β (block d B) M,⟨d,M,hM,rfl⟩,N,hN,hr,fun x => (ha x).1⟩
  choose T hT ht using he
  exact ⟨T,hT,ht⟩

theorem row_chain (β : Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hY : rowOutside W Y i B) :
    rowWeak β W i (chain Y X) = rowWeak β W i Y * rowWeak β W i X := by
  obtain ⟨K,hK⟩ := X.property
  obtain ⟨T,hT,h⟩ := truncations β hW hX hK
  have hl := truncated_weak β hW hK h (fun d => Fixed.bound β (hT d))
  apply Light.Edge.Coarse.ext (XY.freeState β)
  intro a z b w
  have hp := hl ((rowWeak β W i Y).adjoint (atom (XY.freeState β) z)) (atom (XY.freeState β) w)
  simp only [ContinuousLinearMap.adjoint_inner_left] at hp
  exact tendsto_nhds_unique (truncated_exterior β hW hK h hY z w) hp

theorem row_chain_reverse (β : Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hY : rowOutside W Y i B) :
    rowWeak β W i (chain X Y) = rowWeak β W i X * rowWeak β W i Y := by
  have h := row_chain β hW (rowOn_dagger hX) (rowOutside_dagger hY)
  rw [← dagger_chain,Heat.rowWeak_dagger,Heat.rowWeak_dagger,Heat.rowWeak_dagger] at h
  exact reverse_adjoint (H := Whole β) _ _ _ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
