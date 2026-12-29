module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Uniform.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Uniform.Tail
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! Vanishing digit budgets make the uniform high-register projection
fix the actual vacuum in the full Hilbert ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter Matrix UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator Topology

open NonGaussian (betaChi)
open Equator.Plane.Tail (quota)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {A : Sites} {k : ℕ → ℕ}

/-- This residual is measured before any physical compression. -/
theorem residual (V : Ultrafilter Index) (X : Ultra.operators Wave.Layer) :
    Tendsto (fun p => ‖Wave.state.val p - X.val p (Wave.state.val p)‖ ^ 2) V
      (𝓝 (‖Ultra.vector V Wave.state - Ultra.operator V X (Ultra.vector V Wave.state)‖ ^ 2)) := by
  rw [Ultra.operator_vector,← map_sub]
  exact (Ultra.norm_vector V (Wave.state - Ultra.act X Wave.state)).pow 2

def trim (A : Sites) (k : ℕ → ℕ) : Table (upper A k) :=
  ⟨fun _ => uniformProject _,1,fun _ => norm_uniformProject_le _⟩

theorem trim_on (hV : (V : Filter Index) ≤ mesh U) (A : Sites) (k : ℕ → ℕ) :
    Wave.On V (patch A) (trim A k).family :=
  (trim A k).on_patch ((fit hV A k).mono fun _ hp => ⟨Finset.sdiff_subset,hp.2⟩)

theorem trim_star (hV : (V : Filter Index) ≤ mesh U) (A : Sites) (k : ℕ → ℕ) :
    IsSelfAdjoint ((trim A k).read V) :=
  (trim A k).selfAdjoint ((fit hV A k).mono fun _ hp =>
    ⟨Finset.sdiff_subset.trans hp.2,uniformProject_star _⟩)

theorem trim_vacuum (hV : (V : Filter Index) ≤ mesh U)
    (h : Tendsto (fun i => quota betaChi (A i) (k i)) U (𝓝 0)) :
    (trim A k).read V (Ultra.vector V Wave.state) = Ultra.vector V Wave.state := by
  let Q := trim A k
  have ht : Tendsto (fun p : Index => (quota betaChi (A p.1) (k p.1)) ^ 2 / 8) V (𝓝 0) := by
    simpa only [Function.comp_apply,zero_pow (by decide : 2 ≠ 0),zero_div] using
      ((h.comp (first hV)).pow 2).div_const 8
  have hz : ‖Ultra.vector V Wave.state - Q.read V (Ultra.vector V Wave.state)‖ ^ 2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto (residual V Q.family) ht ?_
    filter_upwards [fit hV A k] with p hp
    have hb : upper A k p ⊆ Patch.total p := Finset.sdiff_subset.trans hp.2
    rw [Q.family_apply hb]
    exact vacuumAt_uniform_digits_sample_sq (A p.1) hp.1 hb
  exact (sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
    (le_antisymm hz (sq_nonneg _))))).symm

theorem exists_budget (A : Sites) :
    ∃ k : ℕ → ℕ, Tendsto (fun i => quota betaChi (A i) (k i)) atTop (𝓝 0) := by
  choose k hk using fun i : ℕ => ((Equator.Plane.Tail.small betaChi (A i)).eventually_lt_const
    (show 0 < 1 / ((i:ℝ)+1) by positivity)).exists
  exact ⟨k,squeeze_zero (fun i => Equator.Plane.Tail.quota_nonneg _ _ _)
    (fun i => (hk i).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- The resulting low-register matrix may still depend on all three
indices. Its bound is the original bound on the full operator. -/
theorem compressed (hV : (V : Filter Index) ≤ mesh U) {X : Ultra.operators Wave.Layer}
    (hx : Wave.On V (patch A) X) (k : ℕ → ℕ) :
    ∃ T : Table (low A k),
      (trim A k).read V * Ultra.operator V X * (trim A k).read V =
        (trim A k).read V * T.read V := by
  classical
  obtain ⟨C,hC⟩ := X.property
  let Q := trim A k
  let test (p : Index) (B : Mat (low A k p)) :=
    Q.family.val p * X.val p * Q.family.val p =
      Q.family.val p * Edge.Coarse.act (low A k p) B p
  have ht : ∀ᶠ p in V, ∃ B : Mat (low A k p), ‖B‖ ≤ C ∧ test p B := by
    filter_upwards [hx,fit hV A k] with p ⟨hD,M,hM⟩ hp
    have hs : low A k p ⊆ (patch A).bits p := low_bits hp.1
    have hf : upper A k p ⊆ Patch.total p := Finset.sdiff_subset.trans hD
    have hn := hC p
    rw [hM,Edge.norm_onRegion] at hn
    refine ⟨uniformCompressed hs M,(norm_uniformCompressed_le hs M).trans hn,?_⟩
    unfold test
    rw [Q.family_apply hf,hM,Edge.Coarse.act_of_subset _ (hs.trans hD)]
    exact onRegion_uniform_compress hs hD M
  have hh (p : Index) : ∃ B : Mat (low A k p), ‖B‖ ≤ C ∧
      ((∃ B : Mat (low A k p), ‖B‖ ≤ C ∧ test p B) → test p B) := by
    by_cases h : ∃ B : Mat (low A k p), ‖B‖ ≤ C ∧ test p B
    · obtain ⟨B,hb,hB⟩ := h
      exact ⟨B,hb,fun _ => hB⟩
    exact ⟨0,(norm_zero).trans_le ((norm_nonneg _).trans (hC p)),fun h' => (h h').elim⟩
  choose B hb hB using hh
  let T : Table (low A k) := ⟨B,C,hb⟩
  refine ⟨T,Ultra.operator_ext V ?_⟩
  intro x
  change Ultra.operator V Q.family (Ultra.operator V X
    (Ultra.operator V Q.family (Ultra.vector V x))) =
      Ultra.operator V Q.family (Ultra.operator V T.family (Ultra.vector V x))
  simp only [Ultra.operator_vector]
  apply Ultra.vector_eq
  filter_upwards [ht] with p hp
  exact DFunLike.congr_fun (hB p hp) (x.val p)

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
