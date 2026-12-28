module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Noise

/-! Erase every external Gaussian noise by successive sign changes.
The retained table is unchanged when its labels avoid the marked
positions. The spin signals themselves need not be independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

open Response.Probe (flip flip_self flip_fst flip_other reflect_average)

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I} {n : ℕ}
    (e : Fin n ↪ I × Fin 2)

def magnetic (T : Grid.Table I) (e : Fin n ↪ I × Fin 2) : Observable :=
  fun σ => ∏ i, T.signal (e i) σ

private def partialMark (T : Grid.Table I) (e : Fin n ↪ I × Fin 2)
    (s : Finset (Fin n)) (p : Sample I) (i : Fin n) : ℝ :=
  if i ∈ s then T.signal (e i) p.1 else output T.signal p (e i)

omit [Fintype I] in
private theorem partial_sum (T : Grid.Table I) (s : Finset (Fin n)) (p : Sample I)
    (k : Fin n) (hk : k ∉ s) :
    (∏ i, partialMark T e s p i) + (∏ i, partialMark T e s (flip (e k) p) i) =
      2 * ∏ i, partialMark T e (insert k s) p i := by
  have hp : ∏ i ∈ Finset.univ.erase k, partialMark T e s (flip (e k) p) i =
      ∏ i ∈ Finset.univ.erase k, partialMark T e s p i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hn := (Finset.mem_erase.mp hi).1
    simp only [partialMark, output, flip_fst, flip_other _ (e.injective.ne hn)]
  have hs : ∏ i ∈ Finset.univ.erase k, partialMark T e (insert k s) p i =
      ∏ i ∈ Finset.univ.erase k, partialMark T e s p i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [partialMark, (Finset.mem_erase.mp hi).1]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
    ← Finset.prod_erase_mul Finset.univ (partialMark T e s (flip (e k) p)) (Finset.mem_univ k),
    ← Finset.prod_erase_mul Finset.univ (partialMark T e (insert k s) p) (Finset.mem_univ k),
    hp, hs]
  simp only [partialMark, hk, ↓reduceIte, Finset.mem_insert_self, output, flip_self, flip_fst]
  ring

theorem erase {X : Sample I → ℝ} {c : ℝ}
    (hi : Integrable (fun p => X p * mark T e c p) (joint ν I).toMeasure)
    (hx : ∀ k p, X (flip (e k) p) = X p) :
    Integrable (fun p => X p * (magnetic T e p.1 - c)) (joint ν I).toMeasure ∧
    (∫ p, X p * mark T e c p ∂(joint ν I).toMeasure) =
      ∫ p, X p * (magnetic T e p.1 - c) ∂(joint ν I).toMeasure := by
  let F (s : Finset (Fin n)) (p : Sample I) :=
    X p * ((∏ i, partialMark T e s p i) - c)
  have h (s : Finset (Fin n)) : Integrable (F s) (joint ν I).toMeasure ∧
      (∫ p, X p * mark T e c p ∂(joint ν I).toMeasure) =
        ∫ p, F s p ∂(joint ν I).toMeasure := by
    induction s using Finset.induction_on with
    | empty =>
      simpa [F, partialMark, mark] using And.intro hi
        (rfl : (∫ p, X p * mark T e c p ∂(joint ν I).toMeasure) =
          ∫ p, X p * mark T e c p ∂(joint ν I).toMeasure)
    | @insert k s hk ih =>
      obtain ⟨hj, he⟩ := reflect_average (e k) ih.1 (G := F (insert k s)) (fun p => by
        simp only [F, hx]
        linear_combination X p * partial_sum e T s p k hk)
      exact ⟨hj, ih.2.trans he⟩
  simpa [F, partialMark, magnetic] using h Finset.univ

variable {V : Chain.Jet} {H : Chain.Potential} {M : ℝ}

theorem kept_flip (D : Plan T V H M) (hd : ∀ j, (D j).Clear e) (k : Fin n) (p : Sample I) :
    kept ν D (flip (e k) p) = kept ν D p := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hd j
  cases he : D j with
  | flat _ => rfl
  | keep labels U u _ =>
    rw [he] at h
    have hr : Mesh.Root.Trim.restrict u (flip (e k) p) = Mesh.Root.Trim.restrict u p := by
      refine Prod.ext rfl ?_
      funext i
      exact flip_other _ (show (u i.1, i.2) ≠ e k from
        fun hi => h i.1 k (congrArg Prod.fst hi)) p
    simp only [Patch.read, hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
