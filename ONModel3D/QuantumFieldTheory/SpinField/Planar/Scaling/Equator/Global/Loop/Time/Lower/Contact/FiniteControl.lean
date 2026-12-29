module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.CutRefinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Contact

/-! The finite and real contact bounds from the same good radii. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set MeasureTheory Metric Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Net)
open NonGaussian (betaChi)
open FiniteArm
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {V : Filter Light.Index}

/-- At a common good radius, the measured charge controls all moving
contacts and supplies the finite-contact law in the units of that radius. -/
theorem finite_control [V.NeBot] (hν : IsFreeBoundaryState betaChi ν)
    (hU : (U : Filter ℕ) ≤ atTop) (hV : V ≤ Light.mesh U) (ht : Tendsto t U atTop)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal (planeNet N))
    (hrec : RecoveryOn Ω (planeNet N) t U V) (hup : UpperOn Ω (planeNet N) t U V) :
    ∀ᵐ s : ℝ, Control (Plane.entropy ν) Ω N t U s ∧
      (StraightNet Ω (planeNet (Scale.units N s)) 1 → FiniteContact (Scale.units N s) Ω 1) := by
  filter_upwards [bounded_contact hν hU hV ht hΩ hm hrec hup] with s hs
  constructor
  · intro x hx e he u v hu hv
    have h := Plane.strip hν
    have hn : 0 ≤ e u + e v - e (u+v) :=
      ge_of_tendsto (contact_limit hν hx he hu hv)
        (.of_forall fun _ => contact_nonneg h.submod h.translate _ (by positivity) (by positivity))
    rw [netContact_eq _ _ _ (by positivity) (by positivity)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs x hx e he u v hu hv)).trans_eq
      (ENNReal.toReal_ofReal hn)
  intro hn
  obtain ⟨e,_,_,he⟩ := arm_limit hν (fun i => t i+s) U
  have hE : ArmLimit (Plane.entropy ν) t U (fun _ => s) e := he
  have hq := hE.ordered hν
  have hu (u : ℝ) (hu : 0 < u) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧
      ∀ v : ℝ, 0 < v → cutContact Ω (planeNet (Scale.units N s)) 1 0 u v ≤ D := by
    refine ⟨ENNReal.ofReal (e u),ENNReal.ofReal_ne_top,?_⟩
    intro v hv
    have h₁ := hq.arm hv (show 0 < u+v from add_pos hu hv) (le_add_of_nonneg_left hu.le)
    change v * (e v / v) ≤ (u+v)*(e (u+v)/(u+v)) at h₁
    rw [mul_div_cancel₀ _ hv.ne',mul_div_cancel₀ _ (add_pos hu hv).ne'] at h₁
    rw [Scale.cut]
    exact (hs _ tendsto_const_nhds _ hE u v hu hv).trans
      (ENNReal.ofReal_mono (sub_le_iff_le_add.mpr (add_le_add le_rfl h₁)))
  refine ⟨Law.of_net hn hΩ hu,?_⟩
  intro u v ha hb
  obtain ⟨D,hD,hd⟩ := hu _ ha
  exact ne_top_of_le_ne_top hD (hd _ hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
