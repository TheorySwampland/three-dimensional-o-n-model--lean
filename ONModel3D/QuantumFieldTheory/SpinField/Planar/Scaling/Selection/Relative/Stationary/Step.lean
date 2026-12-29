module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Measured.Response

/-! The letter update is stationary to every order on each
stationary arc. The finite quotient used to verify this assertion
is chosen anew for every coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

open Filter Module PowerSeries Terminal Residue Residue.Fixed Selection.Valuation
open Reference (Detector Table Channel)
open UniqueCFT.Rigidity.Arc (complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open scoped Topology

variable {A ι X : Type} [Fintype A] [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X → Table A} {P : Pattern A → MvPowerSeries ι ℝ}
    {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℝ}
    {m : ℕ} {K : Channel m A} {a : Arc ι}

theorem stationary (h : Carries K P F) (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (ha : IsLocalHom a) (he : ∀ i, a (complexSeries ι (F i)) = 0) (x : Pattern A) :
    a (complexSeries ι (update K _ P x)) = a (complexSeries ι (P x)) := by
  apply sub_eq_zero.mp
  ext n
  have hl : IsLocalHom ((readJet n).comp a) := by
    have := readJet_local n
    exact ⟨fun z h => isUnit_of_map_unit a z (isUnit_of_map_unit (readJet n) _ h)⟩
  have hv (i : ι) : ((readJet n).comp a) (complexSeries ι (F i)) = 0 := by
    rw [AlgHom.comp_apply,he,map_zero]
  have ht : read F n (update K _ P x) = read F n (P x) := by rw [h x,read_step hz]
  have hq := congrArg (fun z => (UniqueCFT.Rigidity.Arc.QuotientRing.evaluate F n _ le_rfl hl hv z).val) ht
  have hu : reduction n (a (complexSeries ι (update K _ P x)) - a (complexSeries ι (P x))) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact hq
  exact ((reduction_zero _ _).mp hu n le_rfl).trans (map_zero _).symm

theorem transition (h : Carries K P F) (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (ha : IsLocalHom a) (he : ∀ i, a (complexSeries ι (F i)) = 0)
    (x : Pattern A) (n : ℕ) {u : Pattern A → ℕ → ℝ}
    (hu : ∀ w k, coeff k (a (complexSeries ι (P w))) = (u w k : ℂ)) :
    ∑ w, u ⟨K.support x.1,w⟩ n * (K.block x.1 w).mass x.2 = u x n := by
  have hf := congrArg (coeff n) (stationary h hz ha he x)
  have hc (r : ℝ) : a (complexSeries ι (algebraMap ℝ (MvPowerSeries ι ℝ) r)) = C (r:ℂ) := by
    change a (MvPowerSeries.map (algebraMap ℝ ℂ) (MvPowerSeries.C r)) = _
    rw [MvPowerSeries.map_C]
    exact a.commutes _
  simp only [update_apply,map_sum,map_mul,hc,coeff_mul_C,hu] at hf
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul] using hf

def Recognizes (b : Basis ι ℝ X) (F : ι → MvPowerSeries ι ℝ)
    (P : Pattern A → MvPowerSeries ι ℝ) (p : X → Table A) : Prop :=
  ∀ c : ℝ → X, ∀ v, HasFPowerSeriesAt c v 0 → c 0 = 0 →
    ∀ a : Arc ι, IsLocalHom a → Represents a (chart b v) →
    (∀ i, a (complexSeries ι (F i)) = 0) →
    ∀ x : Pattern A, ∃ u : ℕ → ℝ, Expands (fun t => p (c t) x.1 x.2) u ∧
      ∀ k, coeff k (a (complexSeries ι (P x))) = (u k : ℂ)

omit [Fintype A] in
theorem Recognizes.traces (h : Recognizes b F P p) (D : Detector A X) :
    Traces b D (fun i => complexSeries ι (F i)) P p :=
  fun c v hc h₀ a ha hr he w => h c v hc h₀ a ha hr he ⟨D.sites,w⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary
end
