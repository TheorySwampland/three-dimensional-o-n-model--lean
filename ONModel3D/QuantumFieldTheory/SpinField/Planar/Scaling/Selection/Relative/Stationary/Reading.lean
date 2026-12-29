module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Identity

/-! On a stationary arc the detector law is fixed by the formal
word probabilities. Only the words on the chosen detector sites
are read. The degree-zero offset is allowed to be arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

open Filter Module PowerSeries Terminal Residue Residue.Fixed
open Reference (Detector Table)
open UniqueCFT.Rigidity.Arc (complexSeries complexSeries_X)
open scoped Topology

variable {A ι X : Type} [Fintype A] [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X → Table A} {P : Pattern A → MvPowerSeries ι ℝ}
    {b : Basis ι ℝ X} {D : Detector A X} {F : ι → MvPowerSeries ι ℂ}
    {c : ℝ → X} {v : FormalMultilinearSeries ℝ ℝ X} {a : Arc ι}

/-- Word recognition on arcs where the original drift vanishes. -/
def Traces (b : Basis ι ℝ X) (D : Detector A X) (F : ι → MvPowerSeries ι ℂ)
    (P : Pattern A → MvPowerSeries ι ℝ) (p : X → Table A) : Prop :=
  ∀ c : ℝ → X, ∀ v, HasFPowerSeriesAt c v 0 → c 0 = 0 →
    ∀ a : Arc ι, IsLocalHom a → Represents a (chart b v) → (∀ i, a (F i) = 0) →
    ∀ w : ↥D.sites → A, ∃ u : ℕ → ℝ, Expands (fun t => p (c t) D.sites w) u ∧
      ∀ k, coeff k (a (complexSeries ι (P ⟨D.sites,w⟩))) = (u k : ℂ)

omit [Fintype ι] in
theorem evaluate {u : (↥D.sites → A) → ℕ → ℝ}
    (hu : ∀ w, Expands (fun t => p (c t) D.sites w) (u w)) :
    Expands (fun t => D.eval (p (c t))) (fun k => ∑ w, u w k • D.test w) := by
  filter_upwards [eventually_all.mpr hu] with t ht
  rw [Detector.eval]
  simp only [Finset.smul_sum]
  apply hasSum_sum
  intro w _
  exact ((ht w).smul_const (D.test w)).congr_fun fun k => (mul_smul (t^k) (u w k) (D.test w)).symm

theorem positive {u : (↥D.sites → A) → ℕ → ℝ}
    (hr : Represents a (chart b v)) {t : ι → ℝ}
    (hx : ∀ i, column b D _ P i = MvPowerSeries.C (t i) + MvPowerSeries.X i)
    (hc : ∀ w k, coeff k (a (complexSeries ι (P ⟨D.sites,w⟩))) = (u w k : ℂ))
    (k : ℕ) (hk : k ≠ 0) :
    (∑ w, u w k • D.test w) = v.coeff k := by
  classical
  apply b.equivFunL.injective
  funext i
  have he : complexSeries ι (column b D _ P i) =
      MvPowerSeries.C (t i : ℂ) + MvPowerSeries.X i := by
    rw [hx,map_add,complexSeries_X]
    exact congrArg (· + MvPowerSeries.X i) (MvPowerSeries.map_C _ _)
  rw [column_reading,reading] at he
  have hh := congrArg (fun z => coeff k (a z)) he
  have hC (x : ℂ) : a (MvPowerSeries.C x) = C x := a.commutes _
  simp only [map_add,map_sum,map_mul,hC,coeff_mul_C,hc,coeff_C_of_ne_zero hk,
    zero_add] at hh
  have hc' : (chart b v).coeff k = b.equivFunL (v.coeff k) := rfl
  rw [hr i k,hc'] at hh
  apply Complex.ofReal_injective
  rw [← hh]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,
    Complex.ofReal_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary
end
