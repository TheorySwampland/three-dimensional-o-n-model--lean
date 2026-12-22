module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! A strict fourth cumulant on a fixed mesh limit gives a positive limit
of the normalized deficit on that mesh. Its value is a lower bound for the
limsup over all positive lattice spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2}
  {a : ℕ → Spacing} {μ : FieldLaw 2} {e : SpinSpace 2} {f : Fin 4 → RealTest}

theorem eventually_eq_latticeField (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hF : IsNormalized ν F) :
    ∀ᶠ b in (atBot : Filter Spacing), F b = latticeField (varianceUnit ν hg) b := by
  filter_upwards [eventually_le_atBot (⟨1, zero_lt_one⟩ : Spacing)] with b hb
  exact Mesh.eq_latticeField hg hF hb

theorem eventually_normProduct_pos (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hF : IsNormalized ν F)
    (he : ‖e‖ = 1) (hf : IsQuartet f) :
    ∀ᶠ b in (atBot : Filter Spacing), 0 < normProduct (ν.map (F b)) e f := by
  have h : ∀ᶠ b in (atBot : Filter Spacing), ∀ i,
      0 < ∫ ω, (ω (directionalTest e (f i)))^2
        ∂(ν.map (latticeField (varianceUnit ν hg) b)).toMeasure := by
    refine eventually_all.mpr fun i => ?_
    exact eventually_variance_pos hs ht (isLatticeField (varianceUnit ν hg))
      he (fun _ => rfl) (hf i).1 (hf i).2
  filter_upwards [eventually_eq_latticeField hg hF, h] with b hb hp
  rw [hb]
  exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hp i)

theorem normProduct_pos (hs : IsSpinSymmetric ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hF : IsNormalized ν F) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hd : IsNondegenerate μ) (he : ‖e‖ = 1) (hf : IsQuartet f) :
    0 < normProduct μ e f := by
  have h := (tendsto_atBot_of_vanishing ha).eventually (eventually_eq_latticeField hg hF)
  exact Finset.prod_pos fun i _ =>
    Real.sqrt_pos.mpr (limit_variance_pos hs h hl hd he (fun _ => rfl) (hf i).1)

/-- No extraction depends on the direction or on any of the four tests. -/
theorem hasStrictDeficit (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hF : IsNormalized ν F) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hd : IsNondegenerate μ)
    (hneg : ∀ e, ‖e‖ = 1 → ∀ f, IsQuartet f → fourthCumulant μ e f < 0) :
    HasStrictDeficit ν F a μ := by
  intro e he f hf
  have hp := normProduct_pos hs hg hF ha hl hd he hf
  have hκ := hneg e he f hf
  have hd' : 0 < deficit μ e f := div_pos (neg_pos.mpr hκ) hp
  have hlim := tendsto_deficit hl hp
  refine ⟨eventually_normProduct_pos hs ht hg hF he hf, hκ, hd', hlim, ?_⟩
  exact (EReal.coe_pos.mpr hd').trans_le
    (le_limsup_spacing ha (u := fun b => deficit (ν.map (F b)) e f) hlim)

/-- It suffices to prove strict negativity in any one coordinate. -/
theorem hasStrictDeficit_of_component (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hF : IsNormalized ν F) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hd : IsNondegenerate μ) (i : Fin 2)
    (hneg : ∀ f, IsQuartet f → fourthCumulant μ (EuclideanSpace.single i (1 : ℝ)) f < 0) :
    HasStrictDeficit ν F a μ := by
  refine hasStrictDeficit hs ht hg hF ha hl hd fun e he f hf => ?_
  have h := (tendsto_atBot_of_vanishing ha).eventually (eventually_eq_latticeField hg hF)
  rw [fourthCumulant_eq_component hs h hl i he]
  exact hneg f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio
end
