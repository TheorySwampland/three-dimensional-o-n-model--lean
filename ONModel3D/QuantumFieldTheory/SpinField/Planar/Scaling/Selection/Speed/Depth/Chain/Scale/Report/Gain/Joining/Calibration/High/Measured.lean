module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

/-! Every measured radial system admits arbitrarily high reference
panels. The long period can be any sufficiently large power of the
prescribed integer base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Critical NonGaussian MeasureTheory Filter Network Network.Flow
open Equator.Rigid (Measured)
open Eliminate (low)

variable {Q : FieldLaw 2} {Δ p A u : ℝ} {η : Wide} {β : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest}

theorem measured (s : Spectrum Q Δ) [FiniteDimensional ℝ (low Q Δ p)]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    (hp : 0 ≤ p) (hA : 4096 ≤ A) (hβ : 1 < β)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hη : η.val ≤ 1/10) :
    ∃ d > p, ∃ n : ℕ, ∀ᶠ j : ℕ in atTop, ∃ X : Supply (Fin n) Q Δ p d u η,
      X.F.period = β ∧ X.F.long = j ∧ X.F.protect = A := by
  obtain ⟨δ,hδ,he⟩ := Height.band_eq s.system p
  let d := p+δ/2
  have hd : p < d := by unfold d; linarith
  have hq : d < p+δ := by unfold d; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt d
  let M := m+20
  have hM : d < (M:ℝ) := hm.trans_le (by exact_mod_cast Nat.le_add_right m 20)
  let P := (((M+2)*2:ℕ):ℝ)
  have := s.system.finite P
  let e := stdOrthonormalBasis ℝ (low Q Δ P)
  let a := Mobius.Table.unit/4
  let b := Mobius.Table.unit/2
  have ha : 0 < a := by unfold a Mobius.Table.unit; norm_num
  have hab : a < b := by unfold a b Mobius.Table.unit; norm_num
  obtain ⟨c,hc⟩ := choose s e (show 20 ≤ M by unfold M; omega) hM
    hν hS hf hw hQ hA ha hab (show b ≤ Mobius.Table.unit/2 from le_rfl)
  refine ⟨d,hd,Module.finrank ℝ (low Q Δ P),?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hβ).eventually hc,eventually_gt_atTop 0]
    with j h hj
  obtain ⟨y,hy⟩ := h
  rw [Nat.cast_pow] at hy
  have hP : p ≤ P := (hd.trans hM).le.trans
    (by unfold P; exact_mod_cast (show M ≤ (M+2)*2 by omega))
  exact hy.supply (by exact_mod_cast hβ) hj.ne' le_rfl hP (hp.trans (hd.trans hq).le)
    hd hq (he _ (hd.trans hq).le le_rfl) hu hu' hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
