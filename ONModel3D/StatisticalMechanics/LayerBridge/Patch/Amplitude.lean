module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Volume
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Order
public import Mathlib.MeasureTheory.Measure.Tilted
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Prediction

/-! The ordered law of squared amplitudes in a fixed environment,
os/vector/patch.md, lines 20–35. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open scoped unitInterval

def squareLaw (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) : ProbabilityMeasure (↥D → I) :=
  ⟨(Amplitude.prior D).tilted (fun x => Real.log (Amplitude.aligned β D ρ x)), by
    apply isProbabilityMeasure_tilted
    have hp (x) : 0 < Amplitude.aligned β D ρ x := Amplitude.density_pos _ _ _ _ _ _
    simp only [Real.exp_log (hp _)]
    exact (Amplitude.continuous_density β D ρ ρ 0).integrable_of_hasCompactSupport
      (.of_compactSpace _)⟩

theorem integral_squareLaw (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) (F : C(↥D → I, ℝ)) :
    (∫ x, F x ∂(squareLaw β D ρ).toMeasure) =
      Amplitude.mean D (Amplitude.aligned β D ρ) F := by
  have hp (x) : 0 < Amplitude.aligned β D ρ x := Amplitude.density_pos _ _ _ _ _ _
  simp only [squareLaw, ProbabilityMeasure.coe_mk, integral_tilted, Real.exp_log (hp _),
    smul_eq_mul, Amplitude.mean, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [mul_comm, mul_div_assoc]

theorem integral_squareLaw_mono {D Λ : Finset Site} {β : ℝ} {ρ : Site → ℝ}
    (h : D ⊆ Λ) (hb : 0 ≤ β) (hρ : 0 ≤ ρ) (F : C(↥D → I, ℝ)) (hf : Monotone F) :
    (∫ x, F (Amplitude.read h x) ∂(squareLaw β Λ ρ).toMeasure) ≤
      ∫ x, F x ∂(squareLaw β D ρ).toMeasure := by
  let G := F.comp ⟨Amplitude.read h, Amplitude.continuous_read h⟩
  refine (integral_squareLaw β Λ ρ G).trans_le ?_
  rw [integral_squareLaw]
  exact Amplitude.aligned_antitone h hb hρ F.continuous hf

theorem continuous_squareLaw (β : ℝ) (D : Finset Site) : Continuous (squareLaw β D) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [integral_squareLaw, Amplitude.mean]
  have hw : Continuous (fun p : (Site → ℝ) × (↥D → I) => Amplitude.aligned β D p.1 p.2) :=
    ((Amplitude.continuous_mass β D).comp
      (Amplitude.continuous_profile_param continuous_fst continuous_fst continuous_snd)).mul
    ((Amplitude.continuous_mass β D).comp
      (Amplitude.continuous_profile_param continuous_fst continuous_const
        (AxialComparison.continuous_otherBlock.comp continuous_snd)))
  have hi (g : (Site → ℝ) → (↥D → I) → ℝ) (hg : Continuous g.uncurry) :
      Continuous (fun ρ => ∫ x, g ρ x ∂Amplitude.prior D) :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support (f := g) isCompact_univ
      hg.continuousOn (fun _ x _ hx => (hx (Set.mem_univ x)).elim))
  exact (hi (fun ρ x => F x * Amplitude.aligned β D ρ x)
    ((F.continuous.comp continuous_snd).mul hw)).div (hi (Amplitude.aligned β D) hw)
      (fun ρ => (Amplitude.positive_integral AxialComparison.amplitudePrior
        (Amplitude.continuous_density β D ρ ρ 0) (Amplitude.density_pos β D ρ ρ 0)).ne')

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
