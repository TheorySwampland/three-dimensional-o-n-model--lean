module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative

/-! One section of genuine finite matrices realizes a reading on
two prescribed inputs, after every positive heat gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Equator.Plane (Bit place data)
open Equator.Plane.Bridge (Row place_zero)

open Light.Plane (count)

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

include hW ht

set_option maxHeartbeats 900000 in
/-- One section of fixed digit matrices realizes the reading after every
positive heat gap on both prescribed whole-plane vectors. -/
theorem select_pair {X : Ultra.operators Wave.Layer} {B : ℕ → Finset Sweep.Site}
    (hX : ∀ᶠ i in U, Light.Plane.rowOn W X i (B i)) (x y : Ray.Ambient b U) :
    ∃ (K : ℝ) (T : Ultra.operators (family b)), (∀ n, Edge.Fixed (b n) (B n) K (T.val n)) ∧
      ∀ s : ℝ, 0 < s →
        Ray.smooth b U (count t s) (Ultra.operator U T x) =
          Ray.smooth b U (count t s) (Ultra.operator U (Edge.genuine b W X) x) ∧
        Ray.smooth b U (count t s) (Ultra.operator U T y) =
          Ray.smooth b U (count t s) (Ultra.operator U (Edge.genuine b W X) y) := by
  classical
  have hsurj := Ultra.vector_surjective (E := family b) U
    (Recovery.Plane.Cone.Ray.count_limit ht (show (0:ℝ) < 1 from zero_lt_one))
  obtain ⟨ξ,rfl⟩ := hsurj x
  obtain ⟨η,rfl⟩ := hsurj y
  obtain ⟨K,hK⟩ := X.property
  have hK₀ : 0 ≤ K := (norm_nonneg (X.val (0,0,0))).trans (hK (0,0,0))
  let ε (i : ℕ) := Real.exp (-(t i))
  have hchoose (i : ℕ) (hi : Light.Plane.rowOn W X i (B i)) :=
    Edge.fixed_two (b i) hW hi hK (ξ.val i) (η.val i) (Real.exp_pos (-(t i)))
  let A (i : ℕ) : Whole (b i) →L[ℂ] Whole (b i) :=
    if hi : Light.Plane.rowOn W X i (B i) then (hchoose i hi).choose else 0
  have hfix (i : ℕ) : Edge.Fixed (b i) (B i) K (A i) := by
    by_cases hi : Light.Plane.rowOn W X i (B i)
    · simpa only [A,dite_eq_left hi] using (hchoose i hi).choose_spec.1
    · simpa only [A,dite_eq_right hi] using Edge.fixed_zero (b i) (B i) hK₀
  let T : Ultra.operators (family b) := ⟨A,⟨K,fun i => Edge.Fixed.bound (b i) (hfix i)⟩⟩
  have hε : Tendsto ε U (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have hzero (v : Ultra.sections (family b))
      (hv : ∀ᶠ i in U, ‖Surface.Plane.step (b i) (A i (v.val i)) -
        Surface.Plane.step (b i) (Edge.rowWeak (b i) W i X (v.val i))‖ ≤ ε i) :
      Tendsto (fun i => ‖Surface.Plane.step (b i) ((Ultra.act T v).val i) -
        Surface.Plane.step (b i) ((Ultra.act (Edge.genuine b W X) v).val i)‖) U (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => norm_nonneg _) hv hε
  have hξ := hzero ξ (by
    filter_upwards [hX] with i hi
    simp only [A,dite_eq_left hi]
    exact (hchoose i hi).choose_spec.2.1.le)
  have hη := hzero η (by
    filter_upwards [hX] with i hi
    simp only [A,dite_eq_left hi]
    exact (hchoose i hi).choose_spec.2.2.le)
  refine ⟨K,T,hfix,fun s hs => ?_⟩
  simp only [Ray.smooth,Ray.raiseTo,Ultra.operator_vector]
  exact ⟨replace_after_step b ht hs _ _ hξ,
    replace_after_step b ht hs _ _ hη⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position
end
