module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The annular response estimate applies to the physical truncations
at the two rates of the same deep visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (Window)
open Source.Gate (width width_pos scale)
open Final.Moment (Range MixedPrice MixedEstimate)
open scoped ContDiff Topology BoundedContinuousFunction

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B : ℝ} {m : ℕ}

open Raw.Radial (Data)
open Peak (Sample)

variable {δ C₀ n : ℝ} {z : Sample}

def angularDepth (s : Scene hν hS hp) (r : Rates) (z : Sample) :=
  r.b_x * s.depth z.L z.R z.j

def visit (s : Scene hν hS hp) (r : Rates) (z : Sample) (t σ η : ℝ) : Data where
  F := s.frame r z.L z.R z.j
  w := s.window r z.L z.R z.j
  t := t
  s := σ
  n := angularDepth s r z
  h := exp (-(r.b_h*s.depth z.L z.R z.j))
  ε := η

theorem windowed (hδ : δ ≤ 1/2000) (hr : s.Room r δ C₀)
    (hn : 1000 ≤ angularDepth s r z) (t η : ℝ) {σ : ℝ}
    (hσ : σ ∈ Icc (exp (-(angularDepth s r z))) (exp (angularDepth s r z))) :
    (visit s r z t σ η).Windowed (r.b_f*s.depth z.L z.R z.j/100) := by
  have hm : 0 ≤ s.depth z.L z.R z.j :=
    le_of_mul_le_mul_right (show 0*r.b_x ≤ s.depth z.L z.R z.j*r.b_x by
      rw [zero_mul,mul_comm]
      exact (by norm_num : (0:ℝ) ≤ 1000).trans hn) hr.annulus.1
  have ha := hr.annulus.2.trans (mul_le_mul_of_nonneg_right hδ hr.sensor.1.le)
  have hb := hr.sensor.2.trans (mul_le_mul_of_nonneg_right hδ hr.field.1.le)
  refine ⟨hn,?_,hσ,?_⟩
  · change 10*(r.b_x*_) ≤ _
    linarith only [mul_le_mul_of_nonneg_right ha hm,mul_le_mul_of_nonneg_right hb hm,
      mul_nonneg hr.sensor.1.le hm]
  change exp _ ≤ exp (-(4*(r.b_x*_)))
  rw [exp_le_exp,neg_le_neg_iff]
  linarith only [mul_le_mul_of_nonneg_right ha hm,mul_nonneg hr.sensor.1.le hm]

theorem valid (hδ : δ ≤ 1/2000) (hr : s.Room r δ C₀) (hz : s.Valid z)
    (hd : s.threshold ≤ z.depth) (hn : 1000 ≤ angularDepth s r z)
    {t σ η : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hσ : σ ∈ Icc (exp (-(angularDepth s r z))) (exp (angularDepth s r z))) (hη : 0 < η) :
    (visit s r z t σ η).Valid := by
  have hw := windowed hδ hr hn t η hσ
  refine ⟨hν,?_,(Scene.interior hz hd).2.2,exp_pos _,ht,hw.positive,hw.nonneg,hη,
    hw.gap,hw.narrow (exp_pos _)⟩
  simp only [visit,Scene.frame,Scene.window,Source.Lattice.Window.shrink]
  positivity

theorem ready (hδ : δ ≤ 1/2000) (hr : s.Room r δ C₀)
    (h : FixedEstimate s r O m C K ε (1/40) N ξ) (hz : s.Valid z)
    (ho : ∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) (hd : N ≤ z.depth) (hx : z.ν ≤ ξ)
    (hn : 1000 ≤ angularDepth s r z) {t σ : ℝ} (η : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hσ : σ ∈ Icc (exp (-(angularDepth s r z))) (exp (angularDepth s r z))) :
    (visit s r z t σ η).ready C K ε (s.size z) m := by
  have hw := windowed hδ hr hn t η hσ
  intro R hR hU u x e P B A ha
  have hp : Patch P.double B := e.wide t (hw.narrow (exp_pos _))
  have hb := hw.fit (u := u) ht hU e.radial.2
  exact h z hz ho hd hx hp rfl (hb.range (Tile.single hp) rfl hw.room) _ ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
