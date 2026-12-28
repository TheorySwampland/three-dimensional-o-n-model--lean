module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density

/-! Approximate a genuine magnetic annular observable by bounded
continuous tests on its own open annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

open Planar.Recovery.Strong.Magnetic (info record)
open Planar.Recovery.Strong.Exterior (Cylinder dense)

def shell (a : ℝ) : Set (Point 2) := {x | radius x ∈ Set.Ioo (a/4) (a/2)}

def Germ (a : ℝ) (v : Magnetic Q) : Prop :=
  ∃ X : Field 2 → ℝ, Measurable[info (shell a)] X ∧
    ∃ hX : MemLp X 2 Q.toMeasure, hX.toLp X = v

theorem annular_of_cylinder {F : Test} (h : Cylinder (shell a) F) : Annular a F := by
  obtain ⟨s,P,hP⟩ := h
  intro ω η he
  rw [hP]
  refine congrArg P (funext fun i => ?_)
  apply he i.val.val
  intro x hx
  by_contra hn
  exact hx (i.val.property.2 (subset_tsupport _ hn))

theorem Germ.approx {v : Magnetic Q} (h : Germ a v) (he : 0 < ε) :
    ∃ F : Test, Annular a F ∧ ‖v - probe Q F‖ < ε := by
  obtain ⟨X,hm,hX,rfl⟩ := h
  obtain ⟨Y,hY,hy⟩ := dense Q hm hX (sq_pos_of_pos he)
  obtain ⟨C,_,hc⟩ := hY.bounded
  let F : Test := BoundedContinuousFunction.ofNormedAddCommGroup Y hY.continuous C hc
  refine ⟨F,annular_of_cylinder hY,lt_of_pow_lt_pow_left₀ 2 he.le (lt_of_eq_of_lt ?_ hy)⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hX.toLp X) (probe Q F),hX.coeFn_toLp,
    BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F] with ω hω hx hF
  rw [hω,Pi.sub_apply,probe,hx,hF,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
