module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Design
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Mirror
import Mathlib.Tactic.Linarith

/-! The annulus surrounding each active sensor separates its local
score record from the full physical wall, at a common refresh cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Mesh.Root (Nets)
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell
open scoped Classical

private theorem wall_distance {n r : ℕ} (hn : 0 < n) (hr : 16*n ≤ r)
    {p : Point 2} (hp : ‖p‖ ≤ 4+2) {v : ℝ} (hv : v ≤ 1/4) (x : Site) (hx : x ∈ cubeWall r) :
    40 * Annulus.width n v < ‖x - Annulus.center n p‖ := by
  have hc : ‖Annulus.center n p‖ ≤ (n:ℝ) * (4+2) + 1 := by
    rw [← Grid.norm_embed]
    refine (norm_le_norm_add_norm_sub ((n:ℝ) • p) _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (Annulus.center_le n p)
  have h := norm_le_norm_add_norm_sub (Annulus.center n p) x
  rw [WallGate.Thin.wall_norm hx,norm_sub_rev] at h
  have h₁ : 16*(n:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold Annulus.width
  linarith only [h,hc,h₁,h₂,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)]

variable {s : Panel} {r : ℕ}

/-- One active row has the same endpoint budget as a crop in the original table. -/
theorem wall_endpoint (hs : s.Valid) (hd : s.d ≤ 4) (hr : 16*s.n ≤ r)
    (p : Point 2) (hp : p ∈ carrier s.d) :
    Annulus.Budget (fun η => Height.Endpoint.tv s.ν (s.view η).signal
      (Support.inner (mesh s.n) p (s.h*s.M)) (cubeWall r)) s.E := by
  obtain ⟨u,hu,hu'⟩ := Annulus.room_exists s.N s.b s.w s.Q
    (Annulus.center s.n p) (Annulus.width s.n (s.h*s.M))
  let e := Function.Embedding.refl s.Label
  have hi : Includes s.N s.b s.w e s.n p (100*(s.h*s.M)) :=
    fun j _ => ⟨.inl j,rfl⟩
  have hvw := layout hs.lattice hs.fraction hs.size hs.length hs.phase hs.positive.le hp
    (hs.small.trans (by norm_num)) hs.room le_rfl hi hs.comparable hu' hs.measurable
    (inside s.ν s.z s.W hs.lattice hs.fraction hs.length s.w _ s.x) s.W s.ν
  have ha := (Annulus.wide hs.length hs.room).1
  obtain ⟨h₁,h₂⟩ := Annulus.width_range hs.length
    (by linarith only [hs.width] : s.h*s.M/65536 ≤ s.h*s.M) le_rfl
  let A := Support.inner (mesh s.n) p (s.h*s.M)
  have hp' : ‖p‖ ≤ 4+2 := le_trans hp (add_le_add_left hd _)
  have htv := hs.estimated u s.w _ _ _ _ _ h₁ h₂ hvw A (cubeWall r)
    (Annulus.inner_le hs.lattice ha) (wall_distance hs.lattice hr hp' hs.small)
  have hme := (Height.Variation.tv_test s.ν hvw.measurable A (cubeWall r)).comp
    (show Measurable (Height.level s.N.k s.N.D) from
      Measurable.of_eval (Height.measurable_level s.N.k s.N.D))
  have hint := hme.integrable Height.law.toMeasure
  have eq := refresh hu s.W s.ν s.z s.n s.h s.x e
  dsimp only at eq
  simp only [Function.comp_def,eq] at hint
  simp only [eq] at htv
  exact ⟨fun _ => Height.Endpoint.tv_nonneg ..,hint,htv⟩

theorem wall_budget (hs : s.Valid) (hd : s.d ≤ 4) (hr : 16*s.n ≤ r) :
    ∃ F, Annulus.Budget F (total s.N.k s.m s.d s.h * s.E) ∧
      ∀ η i, (s.view η).pos i ∈ carrier s.d →
        Height.Endpoint.tv s.ν (s.view η).signal
          (Support.inner (mesh s.n) ((s.view η).pos i) (s.h*s.M)) (cubeWall r) ≤ F η := by
  have row (i : s.Label) : ∃ f, Annulus.Budget f s.E ∧
      ∀ η, (s.view η).pos i ∈ carrier s.d →
        Height.Endpoint.tv s.ν (s.view η).signal
          (Support.inner (mesh s.n) ((s.view η).pos i) (s.h*s.M)) (cubeWall r) ≤ f η := by
    by_cases hi : s.base.pos i ∈ carrier s.d
    · exact ⟨_,wall_endpoint hs hd hr _ hi,fun η _ => by rw [s.pos]⟩
    · exact ⟨_,Annulus.Budget.zero hs.nonneg,fun η h => by rw [s.pos] at h; exact (hi h).elim⟩
  choose f hf he using row
  have hD := (Grid.card_le_dimension s.Label).trans hs.dimension
  exact ⟨_,(Annulus.Budget.sum hf).mono (mul_le_mul_of_nonneg_right hD hs.nonneg),
    fun η i hi => (he i η hi).trans (Annulus.Budget.term hf η i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
