module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach.Angle
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Mirror
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Reflection at zero reverses angular translations. Whenever both
records are readable above the plane before and after a step, an angular
step can move between the two sides of the plane pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open QFTInfra.Foundation (Point)
open Recovery.Plane (future futureSpace project mirror_preserving reflected_complex)
open Recovery.Plane.Embedding (pull)
open Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_apply mirror_test_apply point_zero)
open scoped Matrix InnerProductSpace Topology

variable {Q : FieldLaw 2} {θ s : ℝ}

theorem tilt_sector_future (hθ : θ ∈ Ioo 0 Real.pi) (hs : s ∈ Icc 0 θ)
    (x : Point 2) (hx : x ∈ tiltSector θ) : tiltMatrix s *ᵥ x ∈ future := by
  change 0 < (tiltMatrix s *ᵥ x) 0
  rcases hs.1.eq_or_lt with h | h
  · rw [← h,tiltMatrix_id,Matrix.one_mulVec]
    exact hx.1
  have he : Real.sin θ * (tiltMatrix s *ᵥ x) 0 =
      Real.sin (θ-s) * x 0 + Real.sin s * (tiltMatrix θ *ᵥ x) 0 := by
    rw [Real.sin_sub,tiltMatrix_zero,tiltMatrix_zero]
    ring
  refine pos_of_mul_pos_right (he.trans_gt ?_) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hs.2)
      ((sub_le_self _ hs.1).trans hθ.2.le)) hx.1.le)
    (mul_pos (Real.sin_pos_of_pos_of_lt_pi h (hs.2.trans_lt hθ.2)) hx.2)

theorem tilt_pull_future (hθ : θ ∈ Ioo 0 Real.pi) (hs : s ∈ Icc 0 θ)
    (ht : MeasurePreserving (tiltField s) Q.toMeasure Q.toMeasure)
    {Y : Lp ℂ 2 Q.toMeasure} (hY : AEStronglyMeasurable[info (tiltSector θ)] (⇑Y) Q.toMeasure) :
    pull ht Y ∈ futureSpace Q := by
  obtain ⟨g,hg,he⟩ := hY
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨g ∘ tiltField s,hg.comp_measurable (tiltField_info (tilt_sector_future hθ hs)),
      (Lp.coeFn_compMeasurePreserving Y ht).trans (ht.quasiMeasurePreserving.ae_eq_comp he)⟩

private theorem mirror_point_tilt (θ : ℝ) (x : Point 2) :
    Collision.Mirror.point 0 (tiltMatrix θ *ᵥ x) =
      tiltMatrix (-θ) *ᵥ Collision.Mirror.point 0 x := by
  funext i
  fin_cases i
  · change Collision.Mirror.point 0 (tiltMatrix θ *ᵥ x) 0 = (tiltMatrix (-θ) *ᵥ Collision.Mirror.point 0 x) 0
    rw [Collision.Mirror.point_apply,tiltMatrix_zero,tiltMatrix_zero,
      Collision.Mirror.point_apply,Collision.Mirror.point_apply,Real.cos_neg,Real.sin_neg]
    simp only [ite_true,ite_eq_right (show (2 : Fin 3) ≠ 0 by decide)]
    ring
  · change Collision.Mirror.point 0 (tiltMatrix θ *ᵥ x) 1 = (tiltMatrix (-θ) *ᵥ Collision.Mirror.point 0 x) 1
    simp [Collision.Mirror.point_apply,tiltMatrix_one]
  · change Collision.Mirror.point 0 (tiltMatrix θ *ᵥ x) 2 = (tiltMatrix (-θ) *ᵥ Collision.Mirror.point 0 x) 2
    rw [Collision.Mirror.point_apply,tiltMatrix_two,tiltMatrix_two,
      Collision.Mirror.point_apply,Collision.Mirror.point_apply,Real.cos_neg,Real.sin_neg]
    simp only [ite_true,ite_eq_right (show (2 : Fin 3) ≠ 0 by decide)]
    ring

theorem tilt_mirror (s : ℝ) (ω : Field 2) : zeroMirror (tiltField s ω) = tiltField (-s) (zeroMirror ω) := by
  apply ContinuousLinearMap.ext
  intro f
  rw [zeroMirror_apply,tiltField_apply,tiltField_apply,zeroMirror_apply]
  refine congrArg ω (SchwartzMap.ext fun x => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply,mirror_test_apply,point_zero,tiltTest_apply,mirror_point_tilt]

variable (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)

theorem pull_tilt_zero (X : Lp ℂ 2 Q.toMeasure) : pull (ht 0) X = X :=
  Lp.ext ((Lp.coeFn_compMeasurePreserving X (ht 0)).trans
    (.of_eq (funext fun ω => congrArg X (tiltField_zero ω))))

theorem pull_tilt_add (r s : ℝ) (X : Lp ℂ 2 Q.toMeasure) :
    pull (ht s) (pull (ht r) X) = pull (ht (r+s)) X := by
  refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ (ht s)).trans
    (((ht s).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving X (ht r))).trans
      (.trans ?_ (Lp.coeFn_compMeasurePreserving X (ht (r+s))).symm)))
  exact .of_eq (funext fun ω => congrArg X (tiltField_add r s ω))

theorem pull_tilt_mirror (hm : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (s : ℝ) (X : Lp ℂ 2 Q.toMeasure) :
    pull (ht s) (pull hm X) = pull hm (pull (ht (-s)) X) := by
  refine Lp.ext (((Lp.coeFn_compMeasurePreserving _ (ht s)).trans
    ((ht s).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving X hm))).trans
    (.trans ?_ ((Lp.coeFn_compMeasurePreserving _ hm).trans
      (hm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving X (ht (-s))))).symm))
  exact .of_eq (funext fun ω => congrArg X (tilt_mirror s ω))

theorem tilt_project_inner {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {S : LatticeFamily}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {X Y : Lp ℂ 2 Q.toMeasure} {r s v : ℝ}
    (h₁ : pull (ht (r+s)) Y ∈ futureSpace Q) (h₂ : pull (ht v) X ∈ futureSpace Q)
    (h₃ : pull (ht r) Y ∈ futureSpace Q) (h₄ : pull (ht (v+s)) X ∈ futureSpace Q) :
    ⟪project Q (pull (ht (r+s)) Y),project Q (pull (ht v) X)⟫_ℂ =
      ⟪project Q (pull (ht r) Y),project Q (pull (ht (v+s)) X)⟫_ℂ := by
  rw [← reflected_complex hν hS ha hl hn h₁ h₂,← reflected_complex hν hS ha hl hn h₃ h₄]
  let J := pull (mirror_preserving hν hS hl)
  change ⟪J _,_⟫_ℂ = ⟪J _,_⟫_ℂ
  rw [← (pull (ht s)).inner_map_map (J (pull (ht (r+s)) Y)) (pull (ht v) X)]
  dsimp only [J]
  rw [pull_tilt_mirror,pull_tilt_add,pull_tilt_add,add_neg_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
