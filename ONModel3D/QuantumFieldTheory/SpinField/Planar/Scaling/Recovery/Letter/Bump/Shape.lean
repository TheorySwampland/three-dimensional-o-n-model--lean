module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Cover

/-! All coordinates of the letter experiment can use smooth
profiles supported strictly inside the original unit tile. Their
support is contained in the interior of the corresponding fine cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump

open MeasureTheory StatisticalMechanics Critical NonGaussian Metric QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Piece (Row Vector)
local notation "Ω" => SpinConfiguration 2

variable {q r L : ℕ} {t : ℝ} {c i : Site}

structure Shape {q r : ℕ} (t : ℝ) (f : Row q r → RealTest) : Prop where
  compact : ∀ j, HasCompactSupport ⇑(f j)
  support : ∀ j, tsupport ⇑(f j) ⊆ Metric.ball (center j) (radius q r)
  bounded : ∀ j x, f j x ∈ Set.Icc (0:ℝ) 1
  flat : ∀ j x, ‖x - center j‖ ≤ radius q r - t → f j x = 1

theorem shape (ht : 0 < t) (hR : 3*t < radius q r) :
    ∃ f : Row q r → RealTest, Shape t f := by
  let b (j : Row q r) : ContDiffBump (center j) :=
    ⟨radius q r - t,radius q r - t/2,by linarith only [ht,hR],by linarith only [ht]⟩
  let f (j : Row q r) : RealTest := (b j).hasCompactSupport.toSchwartzMap (b j).contDiff
  refine ⟨f,fun j => (b j).hasCompactSupport,fun j => ?_,
    fun j x => ⟨(b j).nonneg' x,(b j).le_one⟩,fun j x hx => ?_⟩
  · exact (b j).tsupport_eq.subset.trans (closedBall_subset_ball
      (show radius q r - t/2 < radius q r from sub_lt_self _ (half_pos ht)))
  exact (b j).one_of_mem_closedBall (mem_closedBall.mpr (by rwa [dist_eq_norm]))

variable {f : Row q r → RealTest}

theorem Shape.strict (hf : Shape t f) (hq : 0 < q) (hr : 0 < r) (j : Row q r) :
    tsupport ⇑(f j) ⊆ Metric.ball (0 : Point 2) (1/2) := by
  intro x hx
  have he := mem_ball.mp (hf.support j hx)
  rw [dist_eq_norm] at he
  rw [mem_ball,dist_zero_right]
  exact interior_tile hq hr he

theorem Shape.owned (hf : Shape t f) (hq : 0 < q) (hr : 0 < r)
    {j : Row q r} {x : Site} (hx : f j (point c L i x) ≠ 0) : x ∈ Piece.cell c L i j := by
  have he := mem_ball.mp (hf.support j (subset_tsupport _ hx))
  rw [dist_eq_norm] at he
  exact inside hq hr he

def read (ν : ProbabilityMeasure Ω) (c : Site) (L : ℕ) (f : Row q r → RealTest)
    (i : Site) (σ : Ω) : Vector q r :=
  fun k => Signal.field (Piece.cell c L i k.1)
    (fun x => unit ν L (factor (radius q r)) * f k.1 (point c L i x)) k.2 σ

theorem continuous_read (ν : ProbabilityMeasure Ω) (c : Site) (L : ℕ)
    (f : Row q r → RealTest) (i : Site) : Continuous (read ν c L f i) :=
  continuous_pi fun _ => Signal.continuous_field _ _ _

def window (ν : ProbabilityMeasure Ω) (c : Site) (L : ℕ) (f : Row q r → RealTest) :
    Letter.Window (Vector q r) c L where
  read := read ν c L f
  measurable i := (continuous_read ν c L f i).measurable
  support i := by
    intro σ τ h
    funext k
    exact Signal.field_dependsOn (Piece.cell c L i k.1)
      (fun x => unit ν L (factor (radius q r)) * f k.1 (point c L i x)) k.2
        (fun x hx => h x (Piece.subset_tile hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump
end
