module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Vector

/-! A weakly convergent sequence of finite-dimensional laws is a
continuous family on the compactified natural numbers. Discarding
a finite prefix makes the coordinate moment controls uniform. -/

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

open TopologicalSpace
open scoped OnePoint

abbrev Stage := OnePoint ℕ

scoped instance stageMeasurable : MeasurableSpace Stage := borel Stage
scoped instance stageBorel : BorelSpace Stage := ⟨rfl⟩

variable {D : Type} [Fintype D]

structure Path (P : Stage → ProbabilityMeasure (D → ℝ)) (c B : ℝ) : Prop where
  continuous : Continuous P
  rate : 0 < c
  size : 1 ≤ B
  bound : ∀ a i, Controlled (P a) c B (fun x => x i)

theorem Joint.path {p : ℕ → ProbabilityMeasure (D → ℝ)} {q : ProbabilityMeasure (D → ℝ)}
    (h : Joint p q) : ∃ (P : Stage → ProbabilityMeasure (D → ℝ)) (c B : ℝ),
      Path P c B ∧ P ∞ = q ∧ ∀ᶠ n : ℕ in atTop, P n = p n := by
  obtain ⟨c,B,hc,hB,hq,hp⟩ := h.bounded
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  let P (i : Stage) := i.elim q fun n => if N ≤ n then p n else q
  have ht : ∀ᶠ n : ℕ in atTop, P n = p n :=
    (eventually_ge_atTop N).mono fun _ hn => ite_eq_left hn
  refine ⟨P,c,B,⟨(OnePoint.continuous_iff_from_nat _).mpr (h.weak.congr' (ht.mono fun _ hj => hj.symm)),
    hc,hB,?_⟩,rfl,ht⟩
  rintro (_ | n) i
  · exact hq i
  change Controlled (if N ≤ n then p n else q) c B _
  split
  · next hn => exact hN n hn i
  · exact hq i

namespace Path

variable {I : Type} [Fintype I] {P : Stage → ProbabilityMeasure (D → ℝ)}
    {c B : ℝ} (h : Path P c B)
include h

theorem tame (i : D) : Tame P (fun _ x => x i) :=
  Tame.controlled h.rate h.size ((continuous_apply i).comp continuous_snd)
    (fun a => h.bound a i)

omit [Fintype I] in
theorem prior (s : I × Fin 2 → D) (v : I → Axis → Fin 2 → D) :
    Prior P (fun u x => x (s u)) (fun i b j x => x (v i b j)) c B :=
  ⟨h.continuous,h.rate,h.size,fun _ => continuous_apply _,
    fun _ _ _ => continuous_apply _,fun a u => h.bound a (s u),
    fun a i b j => h.bound a (v i b j)⟩

theorem tendsto_integral {F : Stage → (D → ℝ) → ℝ} (hf : Tame P F) :
    Tendsto (fun n : ℕ => ∫ x, F n x ∂(P n).toMeasure) atTop
      (𝓝 (∫ x, F ∞ x ∂(P ∞).toMeasure)) :=
  (OnePoint.continuous_iff_from_nat _).mp (hf.integral h.continuous)

theorem centered {F : Stage → (D → ℝ) → ℝ} (hf : Tame P F) :
    Tame P (fun a x => F a x - ∫ y, F a y ∂(P a).toMeasure) :=
  hf.sub (Tame.parameter P (hf.integral h.continuous))

end Path

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
