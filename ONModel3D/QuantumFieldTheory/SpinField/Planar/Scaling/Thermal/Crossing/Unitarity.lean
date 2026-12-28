module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Margin

/-! Pass from angular subspaces to the measures of a two-leg family.
Only vanishing spectral projections are tested, so a continuous energy
spectrum causes no loss at the endpoint. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Bands

open QFTInfra.CFT MeasureTheory Filter
open Critical Critical.Interaction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A : ConformalAction 2 V} (W : Bands A) {μ : Spectrum}

/-- Spectral measures of test vectors vanish on every empty joint
energy and spin band. -/
def Carries (μ : Spectrum) : Prop :=
  ∀ g l b, W.space g l b = ⊥ → μ g {x | x.2 = l ∧ x.1 < b} = 0

theorem lower_bound (h : Relations A) (hs : W.Scalar) (hc : W.Carries μ) (g : Sector) :
    ∀ᵐ x ∂μ g, (x.2:ℝ)+1 ≤ x.1 := by
  have ht (l : ℕ) (q : ℚ) : ∀ᵐ x ∂μ g, (q:ℝ) < (l:ℝ)+1 → ¬ (x.2 = l ∧ x.1 < (q : ℝ)) := by
    by_cases hq : (q:ℝ) < (l:ℝ)+1
    · simpa only [ae_iff, hq, true_implies, not_not] using
        hc g l q (W.empty h hs g l hq)
    · exact Eventually.of_forall fun _ h' => (hq h').elim
  filter_upwards [ae_all_iff.mpr (fun l => ae_all_iff.mpr (ht l))] with x hx
  by_contra! hlt
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hlt
  exact hx x.2 q h₂ ⟨rfl,h₁⟩

theorem spin_bound (h : Relations A) (hs : W.Scalar) (hc : W.Carries μ) :
    Spectrum.SpinBound μ :=
  fun g => (W.lower_bound h hs hc g).mono fun _ hx _ => hx

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ e : ℝ}

theorem supported (h : Relations A) (hs : W.Scalar) (hc : W.Carries μ)
    (hr : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K) :
    Spectrum.Supported μ := fun g => (hr.parity hm hk g).and (W.lower_bound h hs hc g)

/-- The T41 margin from the finite-energy generator relations and
the angular decomposition of the nonvacuum sectors. -/
theorem margin (h : Relations A) (hs : W.Scalar) (hc : W.Carries μ)
    (hr : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K)
    (hconf : Conformal K Δ) (hl : 1/2 < Δ) (hu : Δ ≤ 3/4)
    (he : ∀ᵐ x ∂μ .singlet, e ≤ x.1) : e + 1/1000 < min (4*Δ) (11/4) :=
  hr.expansion.margin hm hk hconf (W.supported h hs hc hr hm hk) hl hu he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Bands
