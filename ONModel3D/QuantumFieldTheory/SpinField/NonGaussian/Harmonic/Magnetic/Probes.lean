module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector

/-! Point reconstruction uses only convergence along moving lattice representatives. A common radius may shrink along any sequence of unit test functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical (Spacing RealTest windowPair componentTest)
open OrderedPhase (samplePoint)
open OrderedPhase.Rotation (averaged gridAverage)
open Volume (density mass)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {v : ℕ → ℕ} {η : ℝ} {i : ℕ} {f g : RealTest}

open Critical (spinMoment sampleCoeff gridMass)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
variable {k : ℕ} {X : Config 2 k} {l : Fin k → Fin 2} {w : Fin k → RealTest}
    {t ε A : ℝ}

open Critical.Rotation (radius_pos radius_tendsto probes probes_bump)

theorem local_of_moving (h : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
    ∀ x : ℕ → Fin k → Site, Lift atTop (v ∘ u) x X →
    Tendsto (fun m => response ν (v (u m)) l (x m)) atTop (𝓝 A)) :
    Local ν v l X A := by
  intro ε hε
  by_contra! he
  have hc (m : ℕ) : ∃ n ≥ m, ∃ x : Fin k → Site,
      dist (point (v n) ∘ x) X ≤ Critical.Rotation.radius m ∧
      ε < |response ν (v n) l x - A| := by
    obtain ⟨n,hn,hm⟩ := ((he _ (radius_pos m)).and_eventually (eventually_ge_atTop m)).exists
    exact ⟨n,hm,hn⟩
  choose u hu x hx hx' using hc
  have ht : Tendsto (fun m => point (v (u m)) ∘ x m) atTop (𝓝 X) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hx radius_tendsto)
  have hr := h u (tendsto_atTop_mono hu tendsto_id) x (tendsto_pi_nhds.mp ht)
  obtain ⟨m,hm⟩ := (Metric.tendsto_nhds.mp hr ε hε).exists
  rw [Real.dist_eq] at hm
  exact (hx' m).not_ge hm.le

variable {c : ℝ}

theorem Located.read (h : Located μ c l X A) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (w : ℕ → Fin k → RealTest) (hw : ∀ m j, IsUnitBumpAt (w m j) (X j) (r m)) :
    Tendsto (fun m => c^k * smear μ l (w m)) atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t,ht,hu⟩ := h (ε/2) (half_pos hε)
  filter_upwards [hr.eventually_le_const ht] with m hm
  rw [Real.dist_eq]
  exact (hu _ fun j => (hw m j).mono hm).trans_lt (half_lt_self hε)

theorem Located.probe (h : Located μ c l X A) :
    Tendsto (fun m => c^k * smear μ l (probes X m)) atTop (𝓝 A) :=
  h.read radius_tendsto _ (probes_bump X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end
