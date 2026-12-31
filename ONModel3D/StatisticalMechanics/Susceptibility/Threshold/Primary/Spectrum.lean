module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Exponent

/-! The bottom seen by an antipodal magnetic pair, at a single conformal
law. The normalized coefficient, the atom and the cutoff refer to the
same vector and the same radial resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction NonGaussian.Pairing Planar.Scaling
open Planar.Scaling.Thermal
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral.Dipole (Profile amplitude exponent)
open Planar.Stress Planar.Stress.Insertion.Radial
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} {μ : Crossing.Spectrum}

/-- The singlet spectral measure at its first visible energy. -/
structure Visible (r : Bond.Radial Q Δ μ) (d : ℝ) (y : Magnetic r.K Δ) : Prop where
  profile : Profile r.K Δ d y
  minimum : ∀ᵐ x ∂μ .singlet, d ≤ x.1
  lower : 2 * Δ ≤ d
  upper : d + 1/1000 < min (4*Δ) (11/4)
  atom : (μ .singlet).real {(d,0)} = amplitude r.K Δ d y ^ 2
  positive : 0 < amplitude r.K Δ d y
  signal : ∀ s > (0 : ℝ), Tendsto (fun t => Bond.Singlet.normalized r.K Δ t s)
    (𝓝[>] 0) (𝓝 (amplitude r.K Δ d y * s^d))

variable (r : Bond.Radial Q Δ μ) (hg : Geometry r.K Δ) (hw : WordBound Q)
    {y : Magnetic r.K Δ} (hy : Profile r.K Δ d y)

include hg hw hy in
private theorem floor_or_higher : ∀ᵐ x ∂μ .singlet, x = (d,0) ∨ d < x.1 := by
  have hu := (lt_min_iff.mp (hy.interval r hg hw).2).2
  filter_upwards [hy.threshold r hg,(r.support hw).1 .singlet] with x hx hs
  rcases hx.eq_or_lt with he|hl
  · have hp : x.2 % 2 = 0 := hs.1
    have ht : x.2 < 2 := by
      have h : (x.2 : ℝ) < 2 := by linarith only [hu,he,hs.2]
      exact_mod_cast h
    exact .inl (Prod.ext he.symm (by change x.2 = 0; omega))
  exact .inr hl

include hg hw hy in
/-- No lattice singlet line is needed to compute the atom. The lower
spectral bound comes from the normalized return of the dipole itself. -/
theorem atom_eq :
    (μ .singlet).real {(d,0)} = amplitude r.K Δ d y ^ 2 := by
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1/2 :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num))
  have hlim : Tendsto (fun t => Bond.Singlet.weight μ t / t^d) (𝓝[>] 0)
      (𝓝 ((μ .singlet).real {(d,0)})) := by
    let B (x : ℝ × ℕ) := (1/2 : ℝ)^x.1 / (1/2 : ℝ)^d
    have hB : Integrable B (μ .singlet) :=
      (r.resolution.axis_integrable (by norm_num : (0:ℝ)<1/2)
        (by norm_num) .singlet).div_const _
    simp_rw [Bond.Singlet.weight,← integral_div]
    rw [← integral_indicator_one (measurableSet_singleton (d,(0:ℕ)))]
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
    · filter_upwards [hi] with t ht
      exact ((r.resolution.axis_integrable ht.1 (by linarith only [ht.2]) .singlet).div_const
        (t^d)).aestronglyMeasurable
    · filter_upwards [hi] with t ht
      filter_upwards [hy.threshold r hg] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg ht.1.le _))]
      unfold B
      rw [← Real.rpow_sub ht.1,← Real.rpow_sub (by norm_num : (0:ℝ)<1/2)]
      exact Real.rpow_le_rpow ht.1.le ht.2.le (sub_nonneg.mpr hx)
    filter_upwards [floor_or_higher r hg hw hy] with x hx
    rcases hx with rfl|hx
    · rw [Set.indicator_of_mem (Set.mem_singleton _),Pi.one_apply]
      exact tendsto_const_nhds.congr' (hi.mono fun t ht =>
        (div_self (Real.rpow_pos_of_pos ht.1 d).ne').symm)
    have hn : x ∉ ({(d,(0:ℕ))} : Set (ℝ × ℕ)) := fun he =>
      hx.ne' (congrArg Prod.fst (Set.mem_singleton_iff.mp he))
    rw [Set.indicator_of_notMem hn]
    have h := (Real.continuousAt_rpow_const 0 (x.1-d)
      (.inr (sub_nonneg.mpr hx.le))).tendsto
    rw [Real.zero_rpow (sub_pos.mpr hx).ne'] at h
    exact (h.mono_left nhdsWithin_le_nhds).congr' (hi.mono fun _ ht => Real.rpow_sub ht.1 _ _)
  rw [Dose.Neutral.Dipole.amplitude,Real.sq_sqrt (Real.sqrt_pos.mp hy.amplitude_pos).le]
  exact tendsto_nhds_unique hlim (hy.weight r hg)

include hg hw in
theorem spectral_of_radial
    (hf : ∀ a, FiniteDimensional ℝ (Band (magneticExtension r.K) Δ a)) :
    ∃! y, Visible r (exponent r.K Δ) y := by
  obtain ⟨d,y,hy⟩ := Dose.Neutral.Dipole.profile r hg hw hf
  rw [hy.exponent hg]
  obtain ⟨hl,hu⟩ := hy.interval r hg hw
  exact ⟨y,⟨hy,hy.threshold r hg,hl,hu,atom_eq r hg hw hy,hy.amplitude_pos,fun _ hs =>
    hy.signal r hg hs⟩,fun _ hz => (hz.profile.unique hg hy).2⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end
