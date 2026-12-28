module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Sample

/-! All mixed derivatives are integrable under the actual observation
law. Restriction of the noise preserves these joint integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
    {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I} {L M : ℝ} {ν : Grid.Law}

namespace Trim

abbrev Sample (I : Type) := SpinConfiguration 2 × (I × Fin 2 → ℝ)

def observed (T : Grid.Table I) (x : Sample I) : I × Fin 2 → ℝ :=
  Grid.report T x.1 x.2

def derivative (T : Grid.Table I) (ν : Grid.Law)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis) (x : Sample I) : ℝ :=
  Posterior.mixed ν T.signal T.velocity (observed T x) n i b

/-- A common condition for both the posterior and the chain. -/
def IntegrableTable (ν : Grid.Law) (T : Grid.Table I) : Prop :=
  ∀ n i b, Integrable (derivative T ν n i b) (ν.toMeasure.prod (Grid.noise I))

theorem integrableTable {r : ℕ} {a B : ℝ} (h : Grid.Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) : IntegrableTable ν T :=
  fun n i b => (Posterior.memLp_sampleMixed ha hB (h.signal ν (Or.inl rfl)) h.velocity
    n i b).integrable (by norm_num)

theorem IntegrableTable.chain (h : IntegrableTable ν T) (M : ℝ) (p : Part) (n : ℕ) :
    Integrable (fun x => Grid.chain ν M p T (observed T x) n)
      (ν.toMeasure.prod (Grid.noise I)) := by
  unfold Grid.chain
  apply Integrable.const_mul
  refine integrable_finsetSum _ fun i _ => ?_
  by_cases hi : Grid.Included T M n i
  · simp only [ite_eq_left hi]
    exact integrable_finsetSum _ fun b _ => (h n i b).const_mul _
  simp only [ite_eq_right hi]
  exact integrable_const _

theorem IntegrableTable.strain (h : IntegrableTable ν T) (M : ℝ) (p : Part) :
    Integrable (fun x => Grid.strain ν M p T (observed T x))
      (ν.toMeasure.prod (Grid.noise I)) :=
  (h.chain M p 2).add (h.chain M p 3)

theorem IntegrableTable.root (h : IntegrableTable ν T) (M : ℝ) (p : Part) :
    Integrable (Grid.root ν M p T) ν.toMeasure :=
  (h.strain M p).integral_prod_left

theorem root_dist (e : J ↪ I) (hT : IntegrableTable ν T) (hU : IntegrableTable ν U)
    (L M : ℝ) (p : Part) :
    (∫ σ, |Grid.root ν M p T σ - Grid.root ν L p U σ| ∂ν.toMeasure) ≤
      ∫ x, |Grid.strain ν M p T (observed T x) -
        Grid.strain ν L p U (observed U (restrict e x))| ∂ν.toMeasure.prod (Grid.noise I) := by
  let f (x : Sample I) := Grid.strain ν M p T (observed T x)
  let g (x : Sample J) := Grid.strain ν L p U (observed U x)
  have hf : Integrable f (ν.toMeasure.prod (Grid.noise I)) := hT.strain M p
  have hg : Integrable g (ν.toMeasure.prod (Grid.noise J)) := hU.strain L p
  have hk := (preserving_restrict ν e).integrable_comp_of_integrable hg
  have hd := (hf.sub hk).abs
  change _ ≤ ∫ x, |(f - g ∘ restrict e) x| ∂ν.toMeasure.prod (Grid.noise I)
  rw [integral_prod _ hd]
  refine integral_mono_ae (((hT.root M p).sub (hU.root L p)).abs)
    hd.integral_prod_left ?_
  filter_upwards [hf.prod_right_ae,hg.prod_right_ae] with σ hs hu
  have hp := preserving_noise e
  have hm := integral_map hp.aemeasurable (f := fun ξ => g (σ,ξ))
    (by rw [hp.map_eq]; exact hu.aestronglyMeasurable)
  rw [hp.map_eq] at hm
  change |(∫ ξ, f (σ,ξ) ∂Grid.noise I) - ∫ ξ, g (σ,ξ) ∂Grid.noise J| ≤ _
  erw [hm, ← integral_sub hs (hp.integrable_comp_of_integrable hu)]
  exact abs_integral_le_integral_abs

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
