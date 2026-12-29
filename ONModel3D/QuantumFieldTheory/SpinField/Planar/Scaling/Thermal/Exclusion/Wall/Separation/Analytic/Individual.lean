module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Cavity

/-! A separate one-point translation identity for each moving
letter, together with distributional conservation away from the
centres, gives the full first-order identity on the angular table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff
open Delete.Exterior.Shell (fraction fraction_pos)
open Delete.Exterior.Packing (History)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {Z : Experiment ι} {s : Marks} {t : ℝ}
    {G : Fin 3 → Point 2 → ℝ} {U : Ultrafilter ι} {V : Ultrafilter (ℝ × ι)}
    {A B C : ℝ} {p d : ℕ}

def impulse (s : Marks) (k l : Fin (s.length+2)) : ℝ :=
  if k = l then rate s k else 0

def Individual (Z : Experiment ι) (U : Ultrafilter ι) (V : Ultrafilter (ℝ × ι))
    (s : Marks) (t : ℝ) : Prop :=
  ∀ k, ∃ f : Point 2 → ℝ, Z.Flat s t (impulse s k) f ∧
    Tendsto (fun z => rate s k * Z.translated s t k z) (V : Filter (ℝ × ι))
      (𝓝 (work (Z.traction U s t) f))

variable {f : Fin (s.length+2) → Point 2 → ℝ}

theorem gathered (h : ∀ k, Z.Flat s t (impulse s k) (f k)) :
    Z.Flat s t (rate s) (fun y => ∑ k, f k y) := by
  refine ⟨ContDiff.sum fun k _ => (h k).smooth,?_,?_⟩
  · intro x hx
    exact Finset.sum_eq_zero fun k _ => (h k).outer _ hx
  intro j
  filter_upwards [eventually_all.mpr (fun k => (h k).localize j)] with y hy
  simp [hy,impulse]

theorem gathered_work (h : ∀ k, Z.Flat s t (impulse s k) (f k))
    (hu : 0 < Z.unit) (hG : ∀ j, ContinuousOn (G j) (Z.free s t)) :
    work G (fun y => ∑ k, f k y) = ∑ k, work G (f k) := by
  unfold work
  rw [← integral_finsetSum _ (fun k _ => (h k).integrable hu hG)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hd (k) := (h k).smooth.differentiable (by simp) x
  simp only [reaction,fderiv_fun_sum (A := f) (u := Finset.univ) (fun k _ => hd k),
    sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem Individual.limit (h : Z.Individual U V s t)
    (hc : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : Distinct s) (hi : Within shell s) (ht : Deformation Z.unit t)
    (hs : Z.Silent s t (Z.traction U s t)) :
    Tendsto (Z.difference s t) (V : Filter (ℝ × ι)) (𝓝 (Z.flux U s t)) := by
  choose f hf he using h
  have hg (j) : ContinuousOn (Z.traction U s t j) (Z.free s t) :=
    continuousOn_const.mul (hc.field_continuous hb hw hA hB hC hd hi ht.regular _)
  rw [change ht U hi,(hc.wind ht s).compare (gathered hf) hc.positive hg hs,
    gathered_work hf hc.positive hg]
  exact (tendsto_finsetSum Finset.univ (fun k _ => he k)).congr
    (fun z => (vertical_sum Z s t z).symm)

theorem Fits.first (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hV : (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry (U : Filter ι))
    (hz : ∀ s, History fraction s → Within shell s → ∀ t, Z.RegularTime t →
      Z.Silent s t (Z.traction U s t))
    (hf : ∀ s, History fraction s → Within shell s → ∀ t, Z.RegularTime t →
      Z.Individual U V s t) : Z.First U := by
  obtain ⟨b,hb',he⟩ := Metric.eventually_nhds_iff.mp (deformation h.positive)
  refine ⟨V,b,hV,hb',fun s hs hi t ht => ?_⟩
  have hd := he (Metric.mem_ball.mp ht)
  exact (hf s hs hi t hd.regular).limit h hb hw hA hB hC (distinct fraction_pos hs) hi hd
    (hz s hs hi t hd.regular)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
