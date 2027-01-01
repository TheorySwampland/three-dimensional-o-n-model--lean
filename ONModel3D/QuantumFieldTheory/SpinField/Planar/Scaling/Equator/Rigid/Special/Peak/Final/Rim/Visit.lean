module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Physical.Interface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed upper bound for the separated covariance
holds on all late observations. The lattice phase does not
alter this constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Rim

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource Pricing)
open Source.Representation
open Source.Lattice (siteAt)
variable {B C D K : ℝ}

open Equator.Quiet.Profile.Insertion (kernel kernel_zero)
variable {E h M D₀ E₀ : ℝ} {c : Point 2}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {δ d δ₀ γ C₀ V L J : ℝ}
open Peak (Sample)
open Optics (Moderate)

def physical (o : Scene hν hS hp) (B : ℝ) :=
  ∃ J ≥ (0:ℝ), ∀ r, o.Room r (1/8) 1 →
    o.Late fun z => Separated (o.frame r z.L z.R z.j) B J

theorem visit (h : Single.Panels o B 1) : physical o B := by
  obtain ⟨Z,R,_,A,_,h₀⟩ := h
  let q := Wall.pointFee Z.base.P Z.C / (1/8)
  let J := Z.base.N*q*q
  have hj : 0 ≤ J := by
    rw [show J = Z.base.N*q^2 by unfold J; rw [sq,mul_assoc]]
    exact mul_nonneg Z.separate.pos.le (sq_nonneg _)
  refine ⟨J,hj,fun r hr => ?_⟩
  obtain ⟨η,hη,N,h₁⟩ := h₀ r hr 1 one_pos
  refine ⟨N,η,hη,fun z hz hd he => ?_⟩
  obtain ⟨_,_,p₀⟩ := h₁ z hz hd he
  have hs := p₀.control.station
  have hh := separated hs.sensor hs.separation hs.threshold
  intro f hc hf x y hxy
  have hp : PositiveSource f (B+1) :=
    ⟨hf.toCompactSource,fun a =>
      ⟨(hf.range a).1,(hf.range a).2.trans (le_add_of_nonneg_right zero_le_one)⟩⟩
  exact hh f hc hp x y hxy

theorem growth (hb : 1 ≤ B) (hk : 0 ≤ J) : Moderate (fun E => loss B E J) := by
  have hh := zero_le_one.trans hb
  unfold loss Boundary.shellCost Optics.amplitude Optics.cost
  repeat' first
    | exact Moderate.variable_price
    | apply Moderate.add
    | apply Moderate.mul
    | apply Moderate.pow
    | apply Moderate.constant; positivity

end Rim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
