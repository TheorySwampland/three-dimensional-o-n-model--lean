module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Entry

/-! The centred stress reading at one public design, before averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

def entry (W : Grid.Window) (ν : Grid.Law) (H : Grid.Marks) (k : ℕ) (ℓ M : ℝ)
    (i j : Fin 3) (t : Grid.Net.Public H) (v : Site) (σ : SpinConfiguration 2) :=
  let D := Grid.Net.table W ν H k ℓ M t
  Grid.centered ν (Response.Root.root ν M (Response.Root.affine (Grid.entry i j) D) D)
    (moveSpin v σ)

theorem measurable_entry (W : Grid.Window) (ν : Grid.Law) (H : Grid.Marks)
    (k : ℕ) (ℓ M : ℝ) (i j : Fin 3) (v : Site) :
    Measurable (fun p : Grid.Net.Public H × SpinConfiguration 2 =>
      entry W ν H k ℓ M i j p.1 v p.2) := by
  have ht := Grid.Net.measurable_table W ν H k ℓ M
  have he := Response.Root.measurable_centered_with ν ht
    (V := fun t => Response.Root.affine (Grid.entry i j) (Grid.Net.table W ν H k ℓ M t))
    (Response.Root.measurable_affine ht (Grid.entry i j))
  have hg : Measurable (fun p : Grid.Net.Public H × SpinConfiguration 2 =>
      (p.1, Posterior.shift v p.2)) :=
    measurable_fst.prodMk ((Posterior.shift v).measurable.comp measurable_snd)
  have hc := he.comp hg
  exact hc

variable {ν : Grid.Law} {k : ℕ} {ℓ M : ℝ}

theorem entry_eq (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (i j : Fin 3) (v : Site) (σ : SpinConfiguration 2) :
    Grid.Net.reading W ν H k ℓ M (moveSpin v σ) i j =
      (k : ℝ)^3 * ℓ⁻¹^3 * ∫ t, entry W ν H k ℓ M i j t v σ ∂(Grid.Net.law H).toMeasure :=
  Grid.entry_raw hν W H hk hℓ hM i j _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public
end
