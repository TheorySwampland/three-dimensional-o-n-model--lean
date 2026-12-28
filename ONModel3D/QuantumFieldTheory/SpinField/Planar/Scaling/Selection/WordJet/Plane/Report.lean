module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Source

/-! Scalar conditional experiments suffice for both actual bases.
Only the local interior comparison needs to see mixed coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset Filter PowerSeries
open Meet.Sparse

variable {ι J K : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {z : ∀ s, Trace (H s)} {v : ∀ s, Fixed.Axis (turn (H s))}
    {B k : ℕ} {d : ℕ → J → ι → ℝ} {r : ℕ → K → ι → ℝ}

theorem Rays.reports (h : Rays l a H z B) (ha : Meet.PositiveScale l a)
    (ht : Fixed.Source l a (fun s => turn (H s)) v B)
    (hc : Tests l a H (fun s => (z s).path (v s) (a s)) k d r) :
    Thread.Reports l a H (fun s => (z s).path (v s) (a s)) k B where
  length := (h.scalar 0).length
  normalized := (h.normalized.and ht.normalized).mono fun _ h₀ x hx =>
    ⟨h₀.1 x hx, h₀.2 x hx⟩
  source m p := h.rows ha m k p
  target p := ht.rows ha k p
  firstLoss m A := h.loss ha m k A
  secondLoss A := ht.loss ha k A
  variation := hc.bound ha

/-- Local tests and common-box experiments. The powers in the
estimates may vary from ray to ray. The finite length exponent is
common because the history itself is common. -/
structure Inputs (l : Filter ι) (a : ι → ℝ) (H : ι → History)
    (z : ∀ s, Trace (H s)) (v : ∀ s, Fixed.Axis (turn (H s)))
    (B k : ℕ) (d : ℕ → J → ι → ℝ) (r : ℕ → K → ι → ℝ) : Prop where
  regular : ∀ᶠ s in l, ∀ x ∈ (H s).law.atoms, Regular ((z s).rows x) (H s).length
  source : ∀ j : ℕ, Shield.Barriers l a H (fun s => (z s).ray (j:ℝ)) ∧
    Shield.Neighborhood l a H (fun s => (z s).ray (j:ℝ)) B
  target : Shield.Barriers l a (fun s => turn (H s)) v ∧
    Shield.Neighborhood l a (fun s => turn (H s)) v B
  localTest : Tests l a H (fun s => (z s).path (v s) (a s)) k d r

theorem Inputs.rays (h : Inputs l a H z v B k d r) (ha : Meet.PositiveScale l a) :
    Rays l a H z B :=
  ⟨h.regular, fun j => (h.source j).1.source ha (h.source j).2⟩

theorem Inputs.reports (h : Inputs l a H z v B k d r) (ha : Meet.PositiveScale l a) :
    Thread.Reports l a H (fun s => (z s).path (v s) (a s)) k B :=
  (h.rays ha).reports ha (h.target.1.source ha h.target.2) h.localTest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
