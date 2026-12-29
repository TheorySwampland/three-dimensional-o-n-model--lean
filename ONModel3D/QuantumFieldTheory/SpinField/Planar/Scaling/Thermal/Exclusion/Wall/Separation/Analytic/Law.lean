module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Isolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Silent

/-! The lattice hypotheses used by the moving angular experiment
involve only the translated letter and the three tensor entries.
In particular the identities have no exterior test, second point,
stress histories, or unknown limit functions as parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (prediction)
open Stress.Fixed.Construction.Displacement (central)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open QFTInfra.LatticeMaximalCorrelation renaming shift → shiftReading
open Cubature (nodes cell)
open CenterGap (precise)

variable {ι : Type*} {l : Filter ι} {U : Ultrafilter ι} {V : Ultrafilter (ℝ × ι)}
    {Z : Experiment ι} {s : Marks} {p d : ℕ} {t A B C : ℝ}

def localAction (N : ι → ℕ) (r : ℝ) (T : Fin 3 → ι → Probe) (Y : ι → Probe)
    (q : ℝ) (f : Point 2 → ℝ) (i : ι) : Probe :=
  ∑ j, ∑ b ∈ nodes (q/2) (N i),
    (cell (N i) * (coeff f j (scale (N i) b) * r⁻¹^3)) • (Y i * shiftReading b (T j i))

def centralRow (N : ι → ℕ) (T : Fin 3 → ι → Probe) (i : ι) : Probe :=
  (N i:ℝ) • ∑ j, central j (T j i)

def LocalStep (l : Filter ι) (N : ι → ℕ) (r : ℝ) (T : Fin 3 → ι → Probe)
    (Y : ι → Probe) : Prop :=
  ∃ L > (0:ℝ), ∀ q : ℝ, 0 < q → q ≤ 1 → ∃ f, Annular q L f ∧
    Tendsto (fun i => prediction (precise N Y i - localAction N r T Y q f i) ⌊q*N i⌋₊) l (𝓝 0)

structure Law (l : Filter ι) (N : ι → ℕ) (r : ℝ) (T : Fin 3 → ι → Probe)
    (X : ι → Probe) : Prop where
  point : LocalStep l N r T X
  stress : ∀ j, LocalStep l N r T (T j)
  conserved : Thin l N (centralRow N T)

theorem Law.restrict {N : ι → ℕ} {r : ℝ} {T : Fin 3 → ι → Probe} {X : ι → Probe}
    (h : Law l N r T X) {L : Filter ι} (hl : L ≤ l) : Law L N r T X := by
  have he (Y) (hy : LocalStep l N r T Y) : LocalStep L N r T Y := by
    obtain ⟨D,hD,hd⟩ := hy
    refine ⟨D,hD,fun q hq hu => ?_⟩
    obtain ⟨f,hf,hh⟩ := hd q hq hu
    exact ⟨f,hf,hh.mono_left hl⟩
  exact ⟨he _ h.point,fun j => he _ (h.stress j),
    fun δ hδ hu => (h.conserved δ hδ hu).mono_left hl⟩

theorem calibrated_letter (h : Law l Z.N Z.unit Z.T Z.X)
    (k : Fin (s.length+2)) (hk : rate s k ≠ 0) :
    Z.Calibrated l (fun i => Z.letters s i k) := by
  cases k using Fin.cases with
  | zero => exact h.point
  | succ k =>
    cases k using Fin.cases with
    | zero => exact (hk rfl).elim
    | succ k =>
      simp only [letters,probes,Parallel.join,Fin.cons_succ]
      exact h.stress _

theorem Fits.individual (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hV : (V : Filter (ℝ × ι)) ≤ CenterGap.steps (U : Filter ι))
    (hz : Law (U : Filter ι) Z.N Z.unit Z.T Z.X)
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t) :
    Z.Individual U V s t := by
  intro k
  by_cases hk : rate s k = 0
  · refine ⟨fun _ => 0,⟨contDiff_const,fun _ _ => rfl,fun j => ?_⟩,?_⟩
    · exact .of_forall fun _ => by simp [impulse,hk]
    simp only [hk,zero_mul,work,reaction,fderiv_const_apply,zero_apply,
      Finset.sum_const_zero,integral_zero]
    exact tendsto_const_nhds
  exact h.one hb hw hA hB hC hV hd hi ht k hk (calibrated_letter hz _ hk)

theorem Fits.first_of_law (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hz : Law (U : Filter ι) Z.N Z.unit Z.T Z.X) :
    Z.First U := by
  let : (CenterGap.steps (U : Filter ι)).NeBot := by
    constructor
    intro he
    have hf : ∀ᶠ _ in CenterGap.steps (U : Filter ι), False := by rw [he]; simp
    exact (eventually_curry_iff.mp hf).exists.choose_spec.exists.choose_spec
  let V := Ultrafilter.of (CenterGap.steps (U : Filter ι))
  have hV : (V : Filter (ℝ × ι)) ≤ CenterGap.steps (U : Filter ι) := Ultrafilter.of_le _
  exact h.first_of_divergence hb hw hA hB hC hV (h.centered hb hC hV hz.conserved)
    (fun _ hd hi _ ht => h.individual hb hw hA hB hC hV hz
      (distinct Delete.Exterior.Shell.fraction_pos hd) hi ht)

theorem Fits.analytic (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hz : Law (U : Filter ι) Z.N Z.unit Z.T Z.X)
    {f : ℝ → ι → ℝ} {x : ℝ} (hf : ∀ u, f (x+u) =ᶠ[(U : Filter ι)] Z.read [] u) :
    Around (Point 2) (Fin 3) (U : Filter ι) f x :=
  h.around hb hw hA hB hC (h.first_of_law hb hw hA hB hC hz) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
