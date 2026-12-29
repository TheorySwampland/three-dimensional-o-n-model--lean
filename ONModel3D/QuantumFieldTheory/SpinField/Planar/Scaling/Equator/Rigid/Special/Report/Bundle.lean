module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Bundle

/-! # Two reports on a common magnetic configuration

Each table takes its own coordinates from the joint sample. Centering
and multiplication are performed before taking the limit of the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical MeasureTheory Filter QFTInfra.Foundation Stress
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law.Limit (Data Stage Tame Path Joint read)
open scoped Topology OnePoint Classical

variable {I J : Type} [Fintype I] [Fintype J]

def layer (ρ : ProbabilityMeasure (Data I)) (e : J → I) (D : Grid.Table J)
    (M : ℝ) (w : Weight J) (n : ℕ) (x : Data I) :=
  (n.factorial:ℝ)⁻¹ * ∑ i, if Grid.Included D M n i then
    ∑ b, w n i b * read ρ e n i b x else 0

def root (ρ : ProbabilityMeasure (Data I)) (e : J → I) (D : Grid.Table J)
    (M : ℝ) (w : Weight J) (x : Data I) :=
  layer ρ e D M w 2 x + layer ρ e D M w 3 x

def covariance (ρ : ProbabilityMeasure (Data I)) (e f : J → I) (D E : Grid.Table J)
    (M : ℝ) (w v : Weight J) :=
  let X := root ρ e D M w
  let Y := root ρ f E M v
  ∫ x, (X x - ∫ y, X y ∂ρ.toMeasure) * (Y x - ∫ y, Y y ∂ρ.toMeasure) ∂ρ.toMeasure

variable {P : Stage → ProbabilityMeasure (Data I)} {c B : ℝ}
    {p : ℕ → ProbabilityMeasure (Data I)} {q : ProbabilityMeasure (Data I)}

theorem layer_tame (h : Path P c B) (e : J → I) (D : Grid.Table J)
    (M : ℝ) (w : Weight J) (n : ℕ) :
    Tame P (fun a => layer (P a) e D M w n) := by
  refine (Tame.constant P (n.factorial:ℝ)⁻¹).mul ?_
  refine Tame.sum (T := fun i a x => if Grid.Included D M n i then
    ∑ b, w n i b * read (P a) e n i b x else 0) Finset.univ ?_
  intro i
  by_cases hi : Grid.Included D M n i
  · simp only [hi,ite_true]
    exact Tame.sum (T := fun b a x => w n i b * read (P a) e n i b x)
      Finset.univ fun b => (Tame.constant P (w n i b)).mul (h.read_tame e n i b)
  simp only [hi,ite_false]
  exact Tame.constant P 0

theorem root_tame (h : Path P c B) (e : J → I) (D : Grid.Table J)
    (M : ℝ) (w : Weight J) :
    Tame P (fun a => root (P a) e D M w) :=
  (layer_tame h e D M w 2).add (layer_tame h e D M w 3)

theorem covariance_tendsto (h : Joint p q) (e f : J → I) (D E : Grid.Table J)
    (M : ℝ) (w v : Weight J) :
    Tendsto (fun j => covariance (p j) e f D E M w v) atTop
      (𝓝 (covariance q e f D E M w v)) := by
  obtain ⟨P,c,B,hP,hq,hp⟩ := h.path
  have ht := hP.tendsto_integral ((hP.centered (root_tame hP e D M w)).mul
    (hP.centered (root_tame hP f E M v)))
  rw [hq] at ht
  exact ht.congr' (hp.mono fun j hj => congrArg (fun ρ => covariance ρ e f D E M w v) hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
