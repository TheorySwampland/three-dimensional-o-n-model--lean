module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! On the coupling of the realizing grid, smooth words converge in complex L².
The second moment is the mixed moment of the concatenation of the word with itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Filter MeasureTheory NonGaussian
open Axis.Purity.Insert (Grid)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (pull)
open Planar.Recovery.Strong.Mesh (field)
open scoped Topology

variable {m : ℕ}

def evaluate (f : Fin m → SpinTest 2) (ω : Field 2) : ℂ := ((∏ i, ω (f i) : ℝ) : ℂ)

private theorem doubled {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {Q : FieldLaw 2}
    {X : Ξ → Field 2} (h : MeasurePreserving X ρ Q.toMeasure) (f : Fin m → SpinTest 2) :
    (∫ w, (∏ i, X w (f i)) ^ 2 ∂ρ) = mixedMoment Q (Fin.append f f) := by
  have hm : Measurable (fun w : Field 2 => ∏ i, w (Fin.append f f i)) :=
    Finset.measurable_prod _ fun _ _ => (continuous_eval_const _).measurable
  rw [mixedMoment, ← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [Fin.prod_univ_add (a := m) (b := m), Fin.append_left, Fin.append_right, sq]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)

def sample (i : ℕ) := field g.F (probeUnit ν g.F g.p) (g.a i)

theorem sample_preserves (i : ℕ) : MeasurePreserving (sample g i) ν.toMeasure
    (law ν g.F (probeUnit ν g.F g.p) (g.a i)).toMeasure :=
  ⟨(lattice_scaled g.raw _ _).1, rfl⟩

theorem sample_mem (f : Fin m → SpinTest 2) (i : ℕ) : MemLp (evaluate f ∘ sample g i) 2 ν.toMeasure := by
  have hlim := Selection.probe_limit_of_tendsto hν g.raw g.probe g.vanishing g.limit
  have hi := (hlim.2 (m+m) (Fin.append f f)).2.1 i
  simp only [Fin.prod_univ_add (a := m) (b := m), Fin.append_left, Fin.append_right, ← sq] at hi
  have hm : Measurable (fun w : Field 2 => ∏ j, w (f j)) :=
    Finset.measurable_prod _ fun _ _ => (continuous_eval_const _).measurable
  exact (Complex.ofRealCLM.comp_memLp' ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi)).comp_measurePreserving
    (sample_preserves g i)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π X (sample g))

theorem coupled (f : Fin m → SpinTest 2) {u : Lp ℂ 2 g.Q.toMeasure}
    (hu : ⇑u =ᵐ[g.Q.toMeasure] evaluate f) :
    Tendsto (fun i => pull (r.mesh i) ((sample_mem g f i).toLp _)) atTop (𝓝 (pull r.field u)) := by
  let F (i : ℕ) (j : Fin m) (w : Ξ) : ℝ := sample g i (π i w) (f j)
  let G (j : Fin m) (w : Ξ) : ℝ := X w (f j)
  refine strong_product (f := F) (g := G)
    (fun i j => ((continuous_eval_const (f j)).measurable.comp
      ((r.measurable i).comp (r.mesh i).measurable)).aestronglyMeasurable)
    (fun j => r.limit (f j)) ?_ ?_ ?_
  · exact fun i => (Lp.coeFn_compMeasurePreserving _ (r.mesh i)).trans
      ((r.mesh i).quasiMeasurePreserving.ae_eq_comp (sample_mem g f i).coeFn_toLp)
  · exact (Lp.coeFn_compMeasurePreserving _ r.field).trans (r.field.quasiMeasurePreserving.ae_eq_comp hu)
  · have hlim := Selection.probe_limit_of_tendsto hν g.raw g.probe g.vanishing g.limit
    change Tendsto (fun i => ∫ w, (∏ j, sample g i (π i w) (f j)) ^ 2 ∂ρ)
      atTop (𝓝 (∫ w, (∏ j, X w (f j)) ^ 2 ∂ρ))
    rw [doubled r.field]
    exact ((hlim.2 _ (Fin.append f f)).2.2).congr fun i =>
      (doubled ((sample_preserves g i).comp (r.mesh i)) f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end
