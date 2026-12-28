module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Recording

/-! Passing to the limit on a whole ordered pair or triple, before
the public average. The smaller table may be any restriction of the
larger one, with common hidden data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

open scoped Classical OnePoint

variable {I J : Type} [Fintype I] [Fintype J]

def read (ρ : ProbabilityMeasure (Data I)) (e : J → I)
    (n : ℕ) (i : Fin n → J) (b : Fin n → Axis) (x : Data I) :=
  meanMixed ρ (fun u : J × Fin 2 => signal (e u.1,u.2))
    (fun j => velocity (e j)) n i b (fun u => signal (e u.1,u.2) x)

def layer (ρ : ProbabilityMeasure (Data I)) (D : Grid.Table I)
    (M : ℝ) (w : Weight I) (n : ℕ) (x : Data I) :=
  (n.factorial:ℝ)⁻¹ * ∑ i, if Grid.Included D M n i then
    ∑ b, w n i b * read ρ id n i b x else 0

def root (ρ : ProbabilityMeasure (Data I)) (D : Grid.Table I)
    (M : ℝ) (w : Weight I) (x : Data I) :=
  layer ρ D M w 2 x + layer ρ D M w 3 x

def pairing (ρ : ProbabilityMeasure (Data I)) (D : Grid.Table I)
    (M : ℝ) (w : Weight I) :=
  let F := root ρ D M w
  ∫ x, (F x - ∫ y, F y ∂ρ.toMeasure) * outside x ∂ρ.toMeasure

namespace Path

variable {P : Stage → ProbabilityMeasure (Data I)} {c B : ℝ}
    (h : Path P c B)
include h

theorem read_tame (e : J → I) (n : ℕ) (i : Fin n → J) (b : Fin n → Axis) :
    Tame P (fun a => read (P a) e n i b) :=
  (h.prior (fun u : J × Fin 2 => signalIndex (e u.1,u.2))
    (fun j => velocityIndex (e j))).read_tame n i b

theorem layer_tame (D : Grid.Table I) (M : ℝ) {w : Stage → Weight I}
    (n : ℕ) (hw : ∀ i b, Continuous (fun a => w a n i b)) :
    Tame P (fun a => layer (P a) D M (w a) n) := by
  refine (Tame.constant P (n.factorial:ℝ)⁻¹).mul ?_
  refine Tame.sum (T := fun i a x => if Grid.Included D M n i then
    ∑ b, w a n i b * read (P a) id n i b x else 0) Finset.univ ?_
  intro i
  by_cases hi : Grid.Included D M n i
  · simp only [hi,ite_true]
    exact Tame.sum (T := fun b a x => w a n i b * read (P a) id n i b x)
      Finset.univ fun b => (Tame.parameter P (hw i b)).mul (h.read_tame id n i b)
  simp only [hi,ite_false]
  exact Tame.constant P 0

theorem root_tame (D : Grid.Table I) (M : ℝ) {w : Stage → Weight I}
    (hw : ∀ n : ℕ, 2 ≤ n → n ≤ 3 → ∀ i b, Continuous fun a => w a n i b) :
    Tame P (fun a => root (P a) D M (w a)) :=
  (h.layer_tame D M 2 (hw 2 le_rfl (by decide))).add
    (h.layer_tame D M 3 (hw 3 (by decide) le_rfl))

theorem pairing_tendsto (D : Grid.Table I) (M : ℝ) {w : Stage → Weight I}
    (hw : ∀ n : ℕ, 2 ≤ n → n ≤ 3 → ∀ i b, Continuous fun a => w a n i b) :
    Tendsto (fun j : ℕ => pairing (P j) D M (w j)) atTop
      (𝓝 (pairing (P ∞) D M (w ∞))) :=
  h.tendsto_integral ((h.centered (h.root_tame D M hw)).mul
    ((h.tame (.inr 0)).mul (h.tame (.inr 1))))

end Path

namespace Joint

variable {p : ℕ → ProbabilityMeasure (Data I)} {q : ProbabilityMeasure (Data I)}
    (h : Joint p q)
include h

theorem pairing_tendsto (D : Grid.Table I) (M : ℝ)
    {w : ℕ → Weight I} {v : Weight I}
    (hw : ∀ n : ℕ, 2 ≤ n → n ≤ 3 → ∀ i b, Tendsto (fun j => w j n i b) atTop (𝓝 (v n i b))) :
    Tendsto (fun j => pairing (p j) D M (w j)) atTop (𝓝 (pairing q D M v)) := by
  obtain ⟨P,c,B,hP,hq,hp⟩ := h.path
  let V (a : Stage) := a.elim v w
  have ht := hP.pairing_tendsto D M (w := V)
    (fun n hl hu i b => (OnePoint.continuous_iff_from_nat _).mpr (hw n hl hu i b))
  rw [hq] at ht
  exact ht.congr' (hp.mono fun j hj => congrArg (fun ρ => pairing ρ D M (w j)) hj)

theorem far_tendsto (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    Tendsto (fun j => ∫ x, |read (p j) id n i b x| ∂(p j).toMeasure) atTop
      (𝓝 (∫ x, |read q id n i b x| ∂q.toMeasure)) := by
  obtain ⟨P,c,B,hP,hq,hp⟩ := h.path
  have ht := hP.tendsto_integral (hP.read_tame id n i b).abs
  rw [hq] at ht
  refine ht.congr' ?_
  filter_upwards [hp] with j hj
  rw [hj]

theorem near_tendsto (e : J → I) (n : ℕ) (i : Fin n → J) (b : Fin n → Axis) :
    Tendsto (fun j => ∫ x, |read (p j) id n (e ∘ i) b x - read (p j) e n i b x|
      ∂(p j).toMeasure) atTop (𝓝 (∫ x, |read q id n (e ∘ i) b x - read q e n i b x|
      ∂q.toMeasure)) := by
  obtain ⟨P,c,B,hP,hq,hp⟩ := h.path
  have ht := hP.tendsto_integral
    ((hP.read_tame id n (e ∘ i) b).sub (hP.read_tame e n i b)).abs
  rw [hq] at ht
  refine ht.congr' ?_
  filter_upwards [hp] with j hj
  rw [hj]

end Joint

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
