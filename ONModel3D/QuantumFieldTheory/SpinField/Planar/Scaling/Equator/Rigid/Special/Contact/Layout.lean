module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition

/-! # Joint geometry of the punctures and the two exterior radii -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete.Cover (Layout)
open Selection.Observation.Estimate.Ward.Detector (point)

structure Room {n : ℕ} (a : Spacing) (x : Fin n → Site) (d H M r m h l R : ℕ)
    (B X : ℝ) : Prop where
  layout : Layout d H M x
  shift : 3*r ≤ d
  inner : 2 ≤ m
  scale : 1024*m ≤ H
  outer : 16*H ≤ 64*R
  cutoff : 4*(64*R) ≤ M
  fixed : 1 ≤ h
  distance : 16*h ≤ l
  large : l ≤ R
  far : 1 ≤ a.val*R
  small : a.val*(64*m:ℕ) ≤ 1
  cost : B*m ≤ (h:ℝ)
  center : ∀ i, x i ∈ box (l/4)
  apart : Apart x h
  bound : ∀ i, ‖point a (x i)‖ ≤ X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
