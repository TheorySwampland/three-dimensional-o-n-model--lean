module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading.Genuine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (family Whole count)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

include hW ht


set_option maxHeartbeats 900000 in
/-- One section of fixed digit matrices realizes the reading after every
positive heat gap on both prescribed whole-plane vectors. -/
theorem select_pair {X : Ultra.operators Wave.Layer} {B : ℕ → Finset Sweep.Site}
    (hX : ∀ᶠ i in U, Plane.rowOn W X i (B i)) (x y : Ray.Ambient ν U) :
    ∃ (K : ℝ) (T : Ultra.operators (family ν)), (∀ n, Edge.Fixed hν (B n) K (T.val n)) ∧
      ∀ s : ℝ, 0 < s →
        Ray.smooth hν U (count t s) (Ultra.operator U T x) =
          Ray.smooth hν U (count t s) (Ultra.operator U (Edge.genuine ν W X) x) ∧
        Ray.smooth hν U (count t s) (Ultra.operator U T y) =
          Ray.smooth hν U (count t s) (Ultra.operator U (Edge.genuine ν W X) y) := by
  classical
  have hsurj := Ultra.vector_surjective (E := family ν) U
    (Ray.count_limit ht (show (0:ℝ) < 1 from zero_lt_one))
  obtain ⟨ξ,rfl⟩ := hsurj x
  obtain ⟨η,rfl⟩ := hsurj y
  obtain ⟨K,hK⟩ := X.property
  have hK₀ : 0 ≤ K := (norm_nonneg (X.val (0,0,0))).trans (hK (0,0,0))
  let ε (i : ℕ) := Real.exp (-(t i))
  have hchoose (i : ℕ) (hi : Plane.rowOn W X i (B i)) :=
    fixed_two hν hW hi hK (ξ.val i) (η.val i) (Real.exp_pos (-(t i)))
  let A (i : ℕ) : Whole ν →L[ℂ] Whole ν :=
    if hi : Plane.rowOn W X i (B i) then (hchoose i hi).choose else 0
  have hfix (i : ℕ) : Edge.Fixed hν (B i) K (A i) := by
    by_cases hi : Plane.rowOn W X i (B i)
    · simpa only [A,dite_eq_left hi] using (hchoose i hi).choose_spec.1
    · simpa only [A,dite_eq_right hi] using Edge.fixed_zero hν (B i) hK₀
  let T : Ultra.operators (family ν) := ⟨A,⟨K,fun i => Edge.Fixed.bound hν (hfix i)⟩⟩
  have hε : Tendsto ε U (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have hzero (v : Ultra.sections (family ν))
      (hv : ∀ᶠ i in U, ‖Plane.step hν (A i (v.val i)) -
        Plane.step hν (Edge.rowWeak ν W i X (v.val i))‖ ≤ ε i) :
      Tendsto (fun i => ‖Plane.step hν ((Ultra.act T v).val i) -
        Plane.step hν ((Ultra.act (Edge.genuine ν W X) v).val i)‖) U (𝓝 0) :=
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
  exact ⟨Plane.replace_after_step hν ht hs _ _ hξ,
    Plane.replace_after_step hν ht hs _ _ hη⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
