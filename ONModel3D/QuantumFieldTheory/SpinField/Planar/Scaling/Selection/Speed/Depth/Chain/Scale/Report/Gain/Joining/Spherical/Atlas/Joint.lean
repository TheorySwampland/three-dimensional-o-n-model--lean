module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Transformation

/-! A simultaneous transport retains the law of all test coordinates
and controls both point values and closed supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
open Letter.Packet.Field.Plane (above mirrorField mirrorTest mirror_apply mirror_twice)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open NonGaussian.Pairing (IntegrableWords)
open Critical QFTInfra.Foundation Stress
open Transformation.Similarity (test test_apply test_compact eq_test)
open Planar.Recovery.Smooth.Exterior.Ball (read factor same_record)
variable {Δ : ℝ} {I : Type} [Fintype I] {Q : FieldLaw 2}
open Planar.Recovery.Smooth.Exterior.Ball (values measurable_values)
open UniqueCFT.Kelvin (inv inv_inv inv_eq_zero inv_smooth)
variable {J : Type} {f g h : J → SpinTest 2}

structure Joint (Q : FieldLaw 2) (Δ : ℝ) (f g : J → SpinTest 2)
    (D : Set (Point 2)) (T : Point 2 → Point 2) (w : Point 2 → ℝ) : Prop where
  law : Q.toMeasure.map (values f) = Q.toMeasure.map (values g)
  compact : ∀ i, HasCompactSupport ⇑(g i)
  support : ∀ i, tsupport ⇑(g i) ⊆ T '' tsupport ⇑(f i)
  point : ∀ i, ∀ x ∈ D, g i (T x) = w x ^ (Δ-3) • f i x

theorem joint_move (hc : ConformalLaw Q Δ) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (r : Spacing) (b : Point 2) :
    Joint Q Δ f (fun i => move Δ r b (f i)) Set.univ (fun x => r.val • x + b)
      (fun _ => r.val) := by
  refine ⟨?_,fun i => test_compact 1 (by simp) b r Δ (hf i),?_,fun i x _ => move_apply ..⟩
  · have hh := move_law hc r b
    have he := Measure.map_map (μ := Q.toMeasure) (measurable_values f) hh.measurable
    rw [hh.map_eq] at he
    exact he
  intro i
  have ht : Continuous (fun x : Point 2 => r.val • x + b) := by fun_prop
  refine closure_minimal ?_ ((hf i).isCompact.image ht).isClosed
  intro y hy
  obtain ⟨x,rfl⟩ := Planar.Recovery.Smooth.Exterior.Ball.shift_onto r.property b y
  refine ⟨x,subset_tsupport _ ?_,rfl⟩
  intro hx
  exact hy ((move_apply _ _ _ _ x).trans (by rw [hx,smul_zero]))

theorem joint_identity (Q : FieldLaw 2) (Δ : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    Joint Q Δ f f Set.univ id (fun _ => 1) := by
  refine ⟨rfl,hf,fun i => ?_,fun i x _ => ?_⟩ <;> simp

theorem joint_comp {D E : Set (Point 2)} {T S : Point 2 → Point 2} {w v : Point 2 → ℝ}
    (a : Joint Q Δ f g D T w) (b : Joint Q Δ g h E S v)
    (hw : ∀ x ∈ D, 0 < w x) (hv : ∀ x ∈ E, 0 < v x) :
    Joint Q Δ f h (D ∩ T ⁻¹' E) (S ∘ T) (fun x => v (T x) * w x) := by
  refine ⟨a.law.trans b.law,b.compact,fun i => ?_,fun i x hx => ?_⟩
  · rw [Set.image_comp]
    exact (b.support i).trans (Set.image_mono (a.support i))
  rw [Function.comp_apply,b.point i _ hx.2,a.point i x hx.1,
    Real.mul_rpow (hv _ hx.2).le (hw _ hx.1).le,smul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
