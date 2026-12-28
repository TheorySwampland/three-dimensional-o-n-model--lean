module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Pair

/-! # The strain reading is independent of the physical spacing -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (blur blur_sub)
open Discrete.Cover (Layout Plateau box_le wordRadius pairRadius Sizes)
open Construction.Displacement (origin_mem)
open Ward.Blur (triple triple_eq triple_sum triple_curl)

variable {n m M r H R : ℕ} {x : Fin n → Site} {a : Spacing} {h : ℝ}
    {y z : Site}
open QFTInfra.Foundation
open Detector (point)
open Discrete (diff)
open Discrete.Common
open Construction.Response
open scoped Topology

variable {F : Difference.Tensor}

open Discrete (moment moment_sum moment_smul tensor Window Raw)
open Construction.Displacement (step_mem negative_mem)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw}
    {l : Fin n → Fin 2} {B : ℝ} {W : Window n}

variable {b : Spacing} {G : Difference.Tensor}

/-- The support radii are measured in lattice cells and stay fixed. -/
def Scaled (a b : Spacing) (F G : Difference.Tensor) : Prop :=
  ∀ i j y, b.val * F i j y = a.val * G i j y

theorem potential_scaled (a b : Spacing) (H : ℕ) (z : Site) :
    Scaled a b (potential a H z) (potential b H z) := by
  intro i j y
  rw [potential,potential]
  ring

theorem word_scaled (a b : Spacing) (H : ℕ) (x : Fin n → Site) :
    Scaled a b (word a H x) (word b H x) := by
  intro i j y
  simp only [word,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => potential_scaled a b H (x k) i j y

theorem pair_scaled (a b : Spacing) (R H : ℕ) (x : Fin 2 → Site) :
    Scaled a b (pairPotential a R H x) (pairPotential b R H x) := by
  unfold pairPotential
  split
  · intro i j y
    simp only [mul_add,Finset.mul_sum]
    exact congrArg₂ (·+·) (potential_scaled a b R (x 0) i j y) (Finset.sum_congr rfl
      fun k _ => potential_scaled a b H (x k-x 0) i j (y-x 0))
  exact word_scaled a b H x

theorem Scaled.soft (hs : Scaled a b F G) (r : ℕ) :
    Scaled a b (soft r F) (soft r G) := by
  intro i j y
  have he : (fun z => b.val * F i j z) = (fun z => a.val * G i j z) :=
    funext (hs i j)
  have ht := congrArg (fun u => triple r u y) he
  change b.val * triple r (F i j) y = a.val * triple r (G i j) y
  simpa only [triple,Source.Local.blur_mul] using ht

theorem Scaled.affine (hs : Scaled a b F G) (hf : Affine a H z F) : Affine b H z G := by
  intro i j y hy
  apply mul_left_cancel₀ a.property.ne'
  rw [← hs i j y,hf i j y hy,mul_add b.val,hs i j z]
  ring

theorem Scaled.velocity (hs : Scaled a b F G) (i : Fin 3) (y : Site) :
    b.val * curl F i y = a.val * curl G i y := by
  have he (j k : Fin 3) (z) := hs j k z
  simp only [curl,Finset.mul_sum,delta,mul_sub,he]

theorem Scaled.diff_eq (hs : Scaled a b F G) (i j : Fin 3) (y : Site) :
    diff a i (curl F j) y = diff b i (curl G j) y := by
  have ha : 0 < a.val := a.property
  have hb : 0 < b.val := b.property
  apply mul_left_cancel₀ (mul_ne_zero ha.ne' hb.ne')
  rw [diff,diff]
  calc
    _ = b.val * (curl F j (y+axisStep i) - curl F j (y-axisStep i)) / 2 := by field_simp
    _ = a.val * (curl G j (y+axisStep i) - curl G j (y-axisStep i)) / 2 := by
      rw [mul_sub,mul_sub,hs.velocity,hs.velocity]
    _ = _ := by field_simp

theorem Scaled.reading_eq (hs : Scaled a b F G) (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (hY : ∀ ω, (U ω).IsSymm)
    (l : Fin n → Fin 2) (x : Fin n → Site) (M : ℕ) :
    reading ν a U l x M (extend a M F) = reading ν b U l x M (extend b M G) := by
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [moment_strain hν hU hY a l x F hy,moment_strain hν hU hY b l x G hy]
  simp only [hs.diff_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
