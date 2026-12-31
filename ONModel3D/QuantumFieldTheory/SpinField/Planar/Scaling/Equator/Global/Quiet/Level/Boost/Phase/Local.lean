module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Peel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Radial.Linear

/-! Lift phases from compact rectangles to an arbitrary bounded open window by localization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase

open Critical Filter MeasureTheory Set
open Planar.Recovery.Plane (space project vacuum)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone planeNet_open planeNet_local)
open Fold (op)
open Tangent (symbol)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {G : Ground H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {U V : Motion H} {A B : H →L[ℂ] H} {F L : Field 2 → ℂ} {f : Field 2 → ℝ}
    {s t : ℝ}
local notation "𝓜" => planeNet G.net

open Critical.Rotation (Plane)
open Rigid.Special.Axis.Transfer (planeComplex)
open Equator.Loop.Time.Light.Plane (rectangle)
open scoped ContDiff

variable {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ : ℝ}
    {ψ χ : Plane → ℝ} {x y : Lp ℝ 2 Q.toMeasure} {D E : Set ℂ}

structure Data (G : Ground H) (j : space Q →ₗᵢ[ℂ] H)
    (hm : RepresentsMoments Q m) (c Δ : ℝ) : Prop where
  unit : Stress.UnitCovariance (Q.map fun w => c • w) Δ
  reads : Radial.Reads hm c
  vacuum_eq : j (Planar.Recovery.Plane.vacuum Q) = G.vacuum
  pieces : ∀ (D : Set ℂ), IsOpen D → Bornology.IsBounded D →
    ∀ {a b : ℂ}, rectangle a b ⊆ D → ∀ {ψ x}, RayReading hm c ψ x →
      planeComplex '' tsupport ψ ⊆ rectangle a b → Screen j x (planeNet G.net D)

namespace Data

variable (d : Data G j hm c Δ)
include d

theorem add (p : RayReading hm c ψ x) (q : RayReading hm c χ y) :
    RayReading hm c (ψ+χ) (x+y) := by
  have h := Radial.sub d.unit d.reads p (Radial.sub d.unit d.reads (Radial.zero d.unit d.reads) q)
  simpa only [zero_sub,sub_neg_eq_add] using h

theorem screen (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (p : RayReading hm c ψ x) (hs : planeComplex '' tsupport ψ ⊆ D) :
    Screen j x (𝓜 D) := by
  obtain ⟨_,r,-⟩ := id p
  let P := fun f => ∃ z, RayReading hm c f z ∧ Screen j z (𝓜 D)
  have h₀ : P 0 := ⟨0,Radial.zero d.unit d.reads,Screen.zero _ _⟩
  have ha : ∀ u v, P u → P v → P (u+v) := by
    rintro u v ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    exact ⟨_,d.add hx hy,hx'.add hy'⟩
  have he (q) (h : q ∈ tsupport ψ) :
      ∃ W ∈ 𝓝 q, ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ W → P f := by
    obtain ⟨S,hS,a,b,hh,h'⟩ := small ho (hs (mem_image_of_mem planeComplex h))
    refine ⟨S,hS,fun f hf hc hu => ?_⟩
    obtain ⟨z,hz⟩ := d.reads f hf hc
    exact ⟨z,hz,d.pieces _ ho hb hh hz ((image_mono hu).trans h')⟩
  obtain ⟨g,-,h₁,h₂,z,hz,hz'⟩ := peel r.compact h₀ ha he ψ r.smooth r.compact
  have hg : g = 0 := by
    funext q
    by_contra hn
    have hh : q ∈ tsupport g := subset_closure (show q ∈ Function.support g from hn)
    exact disjoint_left.mp h₂ hh (h₁ hh)
  rw [hg,sub_zero] at hz
  rwa [Radial.unique d.unit p hz]

theorem cover (p : RayReading hm c ψ x) (s : ℝ) :
    ∃ (D : Set ℂ) (U : Motion H), Bornology.IsBounded D ∧ HasPhase j x s (𝓜 D) U := by
  obtain ⟨_,r,-⟩ := id p
  obtain ⟨R,hR⟩ := (IsCompact.image r.compact coordinates).isBounded.subset_ball 0
  obtain ⟨U,hU⟩ := d.screen Metric.isOpen_ball Metric.isBounded_ball p hR s
  exact ⟨_,_,Metric.isBounded_ball,hU⟩

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase
end
