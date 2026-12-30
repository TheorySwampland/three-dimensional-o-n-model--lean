module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Approximate

/-! Approximate an arbitrary framed row reading on a specified
input by a genuine digit matrix, after one transfer step. -/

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

open Ultra
open Light.Plane (rowOn atom atom_dense)
open Light.Edge (avoid budget tendsto_budget row_reduced eventually_row strong_span)
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] restrict sampleAtom

variable (β : Band) {W : Ultrafilter (ℕ × ℕ)} {B : Finset Sweep.Site} {i : ℕ}
    {X : operators Wave.Layer} {K : ℝ}

set_option maxHeartbeats 680000 in
theorem approximation (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K) (d : ℕ) :
    ∃ T, Fixed β B K T ∧ ∀ {s : Finset Bit} (z : Row s), (∀ j ∈ s, j.2 < d) →
      ‖step β (rowWeak β W i X (atom (XY.freeState β) z)) -
        step β (T (atom (XY.freeState β) z))‖ ≤ 4*K*budget B d := by
  obtain ⟨N,hN,hr⟩ := row_reduced hW hX hK d
  obtain ⟨M,hM,he⟩ := Coarse.vary β i hW N hN
  refine ⟨digit β (block d B) M,⟨d,M,hM,rfl⟩,fun {s} z hd => ?_⟩
  let x := atom (XY.freeState β) z
  have h₁ := row_strong β hW hX x
  have h₂ := (step β).continuous.continuousAt.tendsto.comp (he x).2
  have hb := ((((atom_limit β (pure i) z).comp (eventually_row hW i)).const_mul
    (2*K)).add_const (4*K*budget B d))
  rw [mul_zero,zero_add] at hb
  exact le_of_tendsto_of_tendsto (h₁.sub h₂).norm hb (row_back β hW hK z hd N hN hr)

set_option maxHeartbeats 680000 in
theorem approximation_limit
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K) :
    ∃ T : ℕ → Whole β →L[ℂ] Whole β, (∀ m, Fixed β B K (T m)) ∧
      ∀ x, Tendsto (fun m => step β (T m x)) atTop (𝓝 (step β (rowWeak β W i X x))) := by
  choose T hT h using fun d => approximation β hW hX hK d
  let F (m : ℕ) := (step β).comp (T m)
  have hf (m : ℕ) : ‖F m‖ ≤ K :=
    ((step β).opNorm_comp_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (step_norm β)).trans (Fixed.bound β (hT m)))
  refine ⟨T,hT,fun x => ?_⟩
  refine strong_span (atom_dense (XY.freeState β)) F ((step β).comp (rowWeak β W i X)) hf ?_ x
  rintro _ ⟨a,z,rfl⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he := (tendsto_budget B).const_mul (4*K)
  rw [mul_zero] at he
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [avoid a] with m hm
  rw [norm_sub_rev]
  exact h m z hm

theorem fixed_two (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K)
    (x y : Whole β) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, Fixed β B K T ∧
      ‖step β (T x) - step β (rowWeak β W i X x)‖ < ε ∧
      ‖step β (T y) - step β (rowWeak β W i X y)‖ < ε := by
  obtain ⟨T,hT,h⟩ := approximation_limit β hW hX hK
  have he (z : Whole β) := (tendsto_iff_norm_sub_tendsto_zero.mp (h z)).eventually_lt_const hε
  obtain ⟨m,hx,hy⟩ := ((he x).and (he y)).exists
  exact ⟨T m,hT m,hx,hy⟩

theorem fixed_after_step (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K)
    (x : Whole β) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, Fixed β B K T ∧
      ‖step β (T x) - step β (rowWeak β W i X x)‖ < ε := by
  obtain ⟨T,hT,hx,_⟩ := fixed_two β hW hX hK x x hε
  exact ⟨T,hT,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
