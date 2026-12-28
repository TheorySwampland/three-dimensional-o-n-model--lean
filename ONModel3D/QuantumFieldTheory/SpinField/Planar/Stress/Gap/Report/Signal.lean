module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# Reading the report in the full-lattice state

After averaging the noise, a bounded report test is just a magnetic
observable on the specified annular window. The comparison is uniform
in the number of rows, the coefficients and the noise law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace

variable {A s m : ℕ} {π : ProbabilityMeasure (Pattern 2 (annulus A s))}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {noise : ProbabilityMeasure ℝ}
    {a : Fin m → Site → SpinSpace 2} {C D : ℝ}

open Construction StatisticalMechanics
variable {t L : ℕ} {X H : Observable}

variable {w : (Fin m → ℝ) → ℝ}

def signal (A s : ℕ) (a : Fin m → Site → SpinSpace 2) (σ : SpinConfiguration 2) :
    Fin m → ℝ := fun i => ∑ x ∈ window A s, ⟪a i x, (σ x).val⟫_ℝ

def smooth (noise : ProbabilityMeasure ℝ) (w : (Fin m → ℝ) → ℝ) (v : Fin m → ℝ) : ℝ :=
  ∫ ξ, w (ξ + v) ∂noiseLaw noise m

def average (A s : ℕ) (noise : ProbabilityMeasure ℝ)
    (a : Fin m → Site → SpinSpace 2) (w : (Fin m → ℝ) → ℝ) : Observable :=
  smooth noise w ∘ signal A s a

theorem signal_continuous (A s : ℕ) (a : Fin m → Site → SpinSpace 2) :
    Continuous (signal A s a) := by
  exact continuous_pi fun i => continuous_finsetSum _ fun x _ =>
    continuous_const.inner (𝕜 := ℝ) (continuous_apply x).subtypeVal

theorem smooth_test (noise : ProbabilityMeasure ℝ) (hw : Test w 1) :
    Test (smooth noise w) 1 := by
  have hm : Measurable (fun v : (Fin m → ℝ) × (Fin m → ℝ) => w (v.2 + v.1)) :=
    hw.1.comp (measurable_snd.add measurable_fst)
  exact ⟨(hm.stronglyMeasurable.integral_prod_right' (ν := noiseLaw noise m)).measurable,
    fun v => (hw.comp (measurable_id.add (measurable_const (a := v)))).mean (noiseLaw noise m)⟩

theorem average_bounded (A s : ℕ) (noise : ProbabilityMeasure ℝ)
    (a : Fin m → Site → SpinSpace 2) (hw : Test w 1) :
    IsBoundedObservable (average A s noise a w) :=
  ⟨(smooth_test noise hw).1.comp (signal_continuous A s a).measurable, 1,
    fun _ => (smooth_test noise hw).2 _⟩

theorem average_support (A s : ℕ) (noise : ProbabilityMeasure ℝ)
    (a : Fin m → Site → SpinSpace 2) (w : (Fin m → ℝ) → ℝ) :
    DependsOn (average A s noise a w) (window A s : Set Site) := by
  intro σ τ h
  exact congrArg (smooth noise w) (funext fun i =>
    Finset.sum_congr rfl fun x hx => by rw [h x hx])

theorem report_eq (A s : ℕ) (a : Fin m → Site → SpinSpace 2)
    (σ : Pattern 2 (annulus A s)) (ξ : Fin m → ℝ) :
    report A s a (σ, ξ) = ξ + signal A s a (fillRegion (annulus A s) (exterior 0) σ) := by
  funext i
  refine congrArg (ξ i + ·) (Finset.sum_congr rfl fun x hx => ?_)
  have h := window_annulus A s hx
  simp only [spinAt, fillRegion, dite_eq_left h]

theorem integrate_noise {f : Values s → ℝ} {g : Values (A*s) → ℝ}
    (hf : Test f C) (hg : Test g D) (hw : Test w 1) :
    (∫ ω, f (read s ω.1) * g (read (A*s) ω.1) * w (report A s a ω)
      ∂π.toMeasure.prod (noiseLaw noise m)) =
    ∫ σ, f (read s σ) * g (read (A*s) σ) *
      average A s noise a w (fillRegion (annulus A s) (exterior 0) σ) ∂π.toMeasure := by
  have hu := (continuous_read (A := A) (s := s) s).measurable
  have hv := (continuous_read (A := A) (s := s) (A*s)).measurable
  have hi := (((hf.comp (hu.comp measurable_fst)).mul
    (hg.comp (hv.comp measurable_fst))).mul (hw.comp (continuous_report A s a).measurable)).integrable
      (π.toMeasure.prod (noiseLaw noise m))
  erw [integral_prod _ hi]
  simp only [Function.comp_apply, report_eq, integral_const_mul, average, smooth]

/-- The vacuum wall `L` is contained in the far observed shell. Only
one report test of modulus at most one is needed. -/
theorem vacuum_estimate (hν : IsFreeBoundaryState betaChi ν) (hπ : IsAnnulusLaw A s π)
    (hA : 1 ≤ A) (ht : 0 < t) (hts : t ≤ s) (hL : A * s < L) (hL' : L ≤ 2 * (A * s))
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hi : InnerBound A s t C) (ho : OuterBound ν (A*s) D)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site))
    (noise : ProbabilityMeasure ℝ) (a : Fin m → Site → SpinSpace 2) :
    ∃ w : (Fin m → ℝ) → ℝ, Test w 1 ∧
      vacuum ν X L ≤ |pairing ν X (average A s noise a w)| +
        4 * (C * prediction X t * D) * matchingError A s π noise a := by
  have htl : t ≤ L := (hts.trans (Nat.le_mul_of_pos_left _ hA)).trans hL.le
  obtain ⟨H, hH, hfar, hunit, hval⟩ := vacuum_witness hν (ht.trans_le htl) hX
    (dependsOn_box_mono htl hx)
  have hhe : DependsOn H (shell (A*s) : Set Site) :=
    hfar.mono (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff (Cut.box_subset hL')
      (Cut.box_subset (by omega))))
  have hH' : Test (H ∘ inflate (s := A*s)) 1 :=
    ⟨hH.1.comp (inflate_measurable _), fun _ => (hunit _).le⟩
  obtain ⟨f, g, hf, hg, hpos, he⟩ := joint hν hπ hA ht hts hc hd hi ho hX hx
  obtain ⟨w, hw, hb⟩ := annulus_test π noise a hf hg hpos hH'
  refine ⟨w, hw, ?_⟩
  rw [integrate_noise hf hg hw] at hb
  simp only [Function.comp_apply, inflate_read (far_shell hA s) hhe, ← mul_assoc (f _)] at hb
  rw [← hval, he H hH (hhe.mono (Finset.coe_subset.mpr (shell_window hA s))),
    he _ (average_bounded A s noise a hw) (average_support A s noise a w)]
  exact (le_abs_self _).trans (hb.trans (add_le_add_left (le_abs_self _) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
