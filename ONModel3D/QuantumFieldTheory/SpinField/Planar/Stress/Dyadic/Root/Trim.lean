module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Estimate

import Mathlib.Probability.Independence.Basic

/-! A common noisy table and a smaller table obtained by keeping
all sites near the root and possibly some further sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open ProbabilityTheory

variable {I J : Type} {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I} {L M : ℝ}

/-- The reports and their velocities agree at every retained site. -/
structure Trim (T : Grid.Table I) (U : Grid.Table J) (e : J ↪ I) (L : ℝ) : Prop where
  root : T.root = e U.root
  pos : ∀ j, U.pos j = T.pos (e j)
  signal : ∀ j a, U.signal (j,a) = T.signal (e j,a)
  velocity : ∀ j b a, U.velocity j b a = T.velocity (e j) b a
  covers : ∀ j, Critical.Interaction.radius (T.pos j - T.pos T.root) ≤ L → j ∈ Set.range e

namespace Trim

theorem mono (h : Trim T U e M) (hle : L ≤ M) : Trim T U e L :=
  ⟨h.root,h.pos,h.signal,h.velocity,fun j hj => h.covers j (hj.trans hle)⟩

def noise (e : J ↪ I) (ξ : I × Fin 2 → ℝ) (u : J × Fin 2) : ℝ :=
  ξ (e u.1, u.2)

def restrict (e : J ↪ I) :
    SpinConfiguration 2 × (I × Fin 2 → ℝ) → SpinConfiguration 2 × (J × Fin 2 → ℝ) :=
  Prod.map id (noise e)

theorem included (h : Trim T U e L) (n : ℕ) (i : Fin n → J) :
    Grid.Included T L n (e ∘ i) ↔ Grid.Included U L n i := by
  have hi : Function.Injective (e ∘ i) ↔ Function.Injective i :=
    ⟨fun hp _ _ he => hp (congrArg e he),e.injective.comp⟩
  simp only [Grid.Included,hi,h.pos,h.root,Function.comp_apply,EmbeddingLike.apply_eq_iff_eq]

theorem lift (h : Trim T U e L) {n : ℕ} (i : Fin n → I) (hi : Grid.Included T L n i) :
    ∃ j : Fin n → J, e ∘ j = i := by
  obtain ⟨⟨hn,hr⟩,_,hd⟩ := hi
  have hh (k) := hd k ⟨0,hn⟩
  simp only [hr] at hh
  choose j hj using fun k => h.covers (i k) (hh k)
  exact ⟨j,funext hj⟩

theorem center (h : Trim T U e L) (hT : T.pos T.root = 0) : U.pos U.root = 0 := by
  rw [h.pos,← h.root,hT]

variable [Fintype I] [Fintype J]

theorem preserving_noise (e : J ↪ I) :
    MeasurePreserving (noise e) (Grid.noise I) (Grid.noise J) := by
  let g : J × Fin 2 → I × Fin 2 := fun u => (e u.1,u.2)
  have hg : Function.Injective g := by
    intro u v h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun w : I × Fin 2 => w.2) h)
  have hh : iIndepFun (fun i (ξ : I × Fin 2 → ℝ) => ξ i) (Grid.noise I) :=
    iIndepFun_pi (μ := fun _ : I × Fin 2 => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have he (u : J × Fin 2) : MeasurePreserving (fun ξ : I × Fin 2 → ℝ => ξ (g u))
      (Grid.noise I) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : I × Fin 2 => gaussianReal 0 1) (g u)
  refine ⟨Measurable.of_eval fun u => (he u).measurable,
    ((hh.precomp hg).map_fun_eq_pi_map (fun u => (he u).aemeasurable)).trans ?_⟩
  exact congrArg Measure.pi (funext fun u => (he u).map_eq)

theorem preserving_restrict (ν : Grid.Law) (e : J ↪ I) :
    MeasurePreserving (restrict e)
      (ν.toMeasure.prod (Grid.noise I)) (ν.toMeasure.prod (Grid.noise J)) :=
  (MeasurePreserving.id ν.toMeasure).prod (preserving_noise e)

omit [Fintype I] [Fintype J] in
theorem report (h : Trim T U e L) (σ : SpinConfiguration 2) (ξ : I × Fin 2 → ℝ) (i : J) (j : Fin 2) :
    Grid.report T σ ξ (e i,j) = Grid.report U σ (noise e ξ) (i,j) := by
  rw [Grid.report,Grid.report,h.signal]
  rfl

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
