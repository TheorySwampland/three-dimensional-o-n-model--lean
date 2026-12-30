module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Local
import Mathlib.Tactic.Positivity

/-! Choose the digit depth independently in every thermal row.
The remaining high-digit projection fixes the ultraproduct vacuum,
allowing us to reduce locality to bounded finite tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Matrix Recover
open Equator.Contact.Outer.Multiply.Rows
open Equator.Plane.Tail (quota)
open scoped Matrix.Norms.L2Operator
open scoped Topology

variable (β : ℕ → Band) {U : Ultrafilter ℕ} {V : Ultrafilter Index} {A : Sites} {k : ℕ → ℕ}
    {X Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

theorem residual (V : Ultrafilter Index) (X : Ultra.operators Wave.Layer) :
    Tendsto (fun p => ‖(Surface.state β).val p - X.val p ((Surface.state β).val p)‖ ^ 2) V
      (𝓝 (‖Ultra.vector V (Surface.state β) - Ultra.operator V X (Ultra.vector V (Surface.state β))‖ ^ 2)) := by
  rw [Ultra.operator_vector,← map_sub]
  exact (Ultra.norm_vector V ((Surface.state β) - Ultra.act X (Surface.state β))).pow 2

theorem trim_vacuum (hV : (V : Filter Index) ≤ mesh U)
    (h : Tendsto (fun i => quota (β i) (A i) (k i)) U (𝓝 0)) :
    (trim A k).read V (Ultra.vector V (Surface.state β)) = Ultra.vector V (Surface.state β) := by
  let Q := trim A k
  have ht : Tendsto (fun p : Index => (quota (β p.1) (A p.1) (k p.1)) ^ 2 / 8) V (𝓝 0) := by
    simpa only [Function.comp_apply,zero_pow (by decide : 2 ≠ 0),zero_div] using
      ((h.comp (first hV)).pow 2).div_const 8
  have hz : ‖Ultra.vector V (Surface.state β) - Q.read V (Ultra.vector V (Surface.state β))‖ ^ 2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto (residual β V Q.family) ht ?_
    filter_upwards [fit hV A k] with p hp
    have hb : upper A k p ⊆ Patch.total p := Finset.sdiff_subset.trans hp.2
    rw [Q.family_apply hb]
    exact uniform_digits_sample (β p.1) p.2.1 (A p.1) hp.1 hb
  exact (sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
    (le_antisymm hz (sq_nonneg _))))).symm

theorem exists_budget (A : Sites) :
    ∃ k : ℕ → ℕ, Tendsto (fun i => quota (β i) (A i) (k i)) atTop (𝓝 0) := by
  choose k hk using fun i : ℕ => ((Equator.Plane.Tail.small (β i) (A i)).eventually_lt_const
    (show 0 < 1 / ((i:ℝ)+1) by positivity)).exists
  exact ⟨k,squeeze_zero (fun i => Equator.Plane.Tail.quota_nonneg _ _ _)
    (fun i => (hk i).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {Ω : H} {M B : VonNeumannAlgebra H}

theorem of_low (hU : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter Index) ≤ mesh U)
    (hΩ : S Ω = Ultra.vector V (Surface.state β))
    (hcyc : Dense {y : H | ∃ R : H →L[ℂ] H, R ∈ B ∧ y = R Ω})
    (hc : ∀ Z ∈ region V (patch A) (patch_fit hV A), pullback S Z ∈ B.commutant)
    (hy : ∀ Z ∈ region V (patch A) (patch_fit hV A), Commute Z Y)
    (hl : ∀ k : ℕ → ℕ, ∀ T : Table (low A k), Local S M Y (T.read V))
    {Z : Ultra.operators Wave.Layer} (hz : Wave.On V (patch A) Z) :
    Local S M Y (Ultra.operator V Z) := by
  obtain ⟨d,hd⟩ := exists_budget β A
  obtain ⟨T,hT⟩ := compressed hV hz d
  have hq : (trim A d).read V ∈ region V (patch A) (patch_fit hV A) :=
    ⟨_,trim_on hV A d,rfl⟩
  have hv : (trim A d).read V (S Ω) = S Ω := by
    rw [hΩ,trim_vacuum β hV (hd.mono_left hU)]
  exact Local.of_trim (trim_star hV A d) hT
    (fixed_of_cyclic hcyc (hc _ (region_error hq)) hv) (hy _ hq) (hl d T)

theorem of_insertions (hV : (V : Filter Index) ≤ mesh U)
    (hΩ : S Ω = Ultra.vector V (Surface.state β))
    (hcyc : Dense {y : H | ∃ R : H →L[ℂ] H, R ∈ B ∧ y = R Ω})
    (hc : ∀ Z ∈ region V (patch A) (patch_fit hV A), pullback S Z ∈ B.commutant)
    (hy : ∀ Z ∈ region V (patch A) (patch_fit hV A), Commute Z Y)
    (hi : ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ → ℕ) (P : Table (low A d)),
      ‖P.read V‖ ≤ 1 ∧ IsSelfAdjoint (P.read V) ∧
      ‖Ultra.vector V (Surface.state β) - P.read V (Ultra.vector V (Surface.state β))‖ ≤ ε ∧
      Local S M Y (P.read V * X * P.read V)) : Local S M Y X := by
  apply Local.of_vacuum_cut hcyc
  intro ε hε
  obtain ⟨d,T,hb,ht,hv,hl⟩ := hi ε hε
  have hm := low_mem hV T
  exact ⟨_,hb,ht,hy _ hm,hl,hc _ (region_error hm),by rw [hΩ]; exact hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows
end
