module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Similar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! A single realizing sequence suffices for a single cluster. Either the
derivatives of the separated observations or the corresponding subtracted
lattice sums detect its exact scaling law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Speed (spacing)
open Equator.Orbit
open Observation.Lattice (value motion)
open scoped Topology

/-- Reference-subtracted spatial variation on the original spin moments. -/
def Lattice.balance (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (p : RealTest) (i : Separate.Test) : ℝ :=
  let M := value ν a i.l i.f
  let N := value ν a (fun _ => 0) (fun _ : Fin 2 => p)
  motion ν a i.l i.f - i.n * M / (2 * N) * motion ν a (fun _ => 0) (fun _ : Fin 2 => p)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS in
theorem balance_eq {b : Spacing} (hb : 0 < probeNorm ν S p b) (i : Separate.Test) :
    let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
    Lattice.balance ν b p i = ((z b).val * probeNorm ν S p b) ^ i.n *
      response i p (law ν S (probeUnit ν S p) b) := by
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  have h : 0 < probeNorm ν S p (spacing (-Real.log b.val)) := by rwa [Speed.spacing_neg_log]
  have he := (hasDerivAt_lattice hν hS h i).unique (hasDerivAt_read hS h i)
  rw [Speed.spacing_neg_log] at he
  exact (div_eq_iff (pow_ne_zero i.n (mul_pos (z b).property hb).ne')).mp he |>.trans
    (mul_comm _ _)

include hν hS hp

theorem scales_iff_deriv_on {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ)) :
    (∃ Δ, Scales μ Δ) ↔ ∀ i : Separate.Test,
      Tendsto (fun j => deriv (fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s)))
        (t j)) atTop (𝓝 0) := by
  have hμ : μ ∈ clusterLaws ν S p :=
    ⟨spacing ∘ t, Real.tendsto_exp_neg_atTop_nhds_zero.comp ht, hY⟩
  rw [scales_iff_response_zero hν hS hp hμ]
  constructor
  · intro h i
    rw [← h i]
    exact tendsto_deriv_read hν hS hp ht hY i
  · intro h i
    exact tendsto_nhds_unique (tendsto_deriv_read hν hS hp ht hY i) (h i)

/-- No regularity assumption is made on the spacing sequence other
than vanishing. The box and probe units need only be comparable. -/
theorem scales_iff_balance (ha : Vanishing a)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ)) :
    (∃ Δ, Scales μ Δ) ↔
      ∀ i, Tendsto (fun j => Lattice.balance ν (a j) p i) atTop (𝓝 0) := by
  have hμ : μ ∈ clusterLaws ν S p := ⟨a, ha, hY⟩
  have hl := probe_limit_of_tendsto hν hS hp ha hY
  have hs := Ratio.tendsto_atBot_of_vanishing ha
  obtain ⟨L, U, hL, hU, hc⟩ := probe_comparable hν hS hp
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  let Y (j) := law ν S (probeUnit ν S p) (a j)
  have estimates (i : Separate.Test) : ∀ᶠ j in atTop,
      L ^ i.n * |response i p (Y j)| ≤ |Lattice.balance ν (a j) p i| ∧
      |Lattice.balance ν (a j) p i| ≤ U ^ i.n * |response i p (Y j)| := by
    filter_upwards [hs.eventually hc, hs.eventually (probe_pos hν hS hp)] with j hj hj'
    rw [balance_eq hν hS hj' i, abs_mul, abs_of_pos (pow_pos (mul_pos (z (a j)).property hj') _)]
    exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le hj.1 _) (abs_nonneg _),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hL.le.trans hj.1) hj.2 _) (abs_nonneg _)⟩
  rw [scales_iff_response_zero hν hS hp hμ]
  constructor
  · intro h i
    have hu := (sync_response hl i p).abs.const_mul (U ^ i.n)
    rw [h, abs_zero, mul_zero] at hu
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ((estimates i).mono
        fun _ hj => hj.2) hu)
  · intro h i
    have he := le_of_tendsto_of_tendsto ((sync_response hl i p).abs.const_mul (L ^ i.n))
      (h i).abs ((estimates i).mono fun _ hj => hj.1)
    rw [abs_zero] at he
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right he (pow_pos hL _))
      (abs_nonneg _))

/-- The inferred dimension governs every labelled separated kernel on the
same realization, including the orthogonal and translational action. -/
theorem similar_of_balance (ha : Vanishing a)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ))
    (h : ∀ i, Tendsto (fun j => Lattice.balance ν (a j) p i) atTop (𝓝 0)) :
    FirstZero.Ball.Similar (Equator.Magnetic.kernel μ) (-rate μ p) := by
  have hμ : μ ∈ clusterLaws ν S p := ⟨a, ha, hY⟩
  obtain ⟨Δ, hd⟩ := (scales_iff_balance hν hS hp ha hY).mpr h
  obtain ⟨_, _, hr, hk, _⟩ := Equator.Magnetic.reconstructs hν hS hp hμ
  rw [rate_eq_neg hν hS hp hμ hd, neg_neg]
  exact FirstZero.Ball.similar hr hk hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
end
