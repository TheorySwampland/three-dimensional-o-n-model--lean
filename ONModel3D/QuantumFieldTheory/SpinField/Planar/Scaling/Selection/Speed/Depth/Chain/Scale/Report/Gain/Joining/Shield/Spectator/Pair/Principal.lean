module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pair.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Height
import Mathlib.Tactic.Linarith

/-! Retain the external estimate at the original protection and the prepared estimate at the enlarged protection. Both use the same chosen columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Price (freeBook)
open Critical NonGaussian MeasureTheory Filter Network Network.Flow
open Equator.Rigid (Measured)
open Eliminate (low Label)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)

variable {Q : FieldLaw 2} {Δ p A u a b : ℝ} {η : Wide} {β r : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest}
    (s : Spectrum Q Δ) (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))

open Shield.Spectator.Free (Prepared)
open Letter.Packet.Field.Annulus.Symmetry (sector_finite)

set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

theorem paired_height_external {U : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    (hp : 3 ≤ p) (hA : 4096 ≤ A) (hU : A ≤ U) (hβ : 1 < β)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ Mobius.Table.unit/2)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hη : η.val ≤ 1/10) :
    ∃ d > p, ∃ P : ℝ, d < P ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ P))
      (q : OrthonormalBasis (Fin l) ℝ (sector s.system s.orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), freeBook s e c ∧ ∀ᶠ j : ℕ in atTop,
      ∃ (w : Fin n → Mobius.Table.Outside →₀ ℝ)
        (tw : Grade.Template s e q y a b A β j c w (((β:ℝ)^j)^d / ((β:ℝ)^j)^3))
        (t : Grade.Template s e q y a b U β j c w (((β:ℝ)^j)^d / ((β:ℝ)^j)^3))
        (X₀ : Supply (Fin n) Q Δ p d u η)
        (_ : Transport tw.result.valid tw.result.bound tw.gain X₀),
      t.book = tw.book ∧ t.frame.ends = tw.frame.ends ∧
      t.frame.cost = tw.frame.cost ∧ t.gain.a = tw.gain.a ∧
      tw.PointRows ∧ tw.External hν S f ∧ tw.VacuumRow ∧ tw.spacious ∧
      t.PointRows ∧ t.VacuumRow ∧ t.spacious ∧
      ∀ C₀ : ℝ, ∃ (X : Supply (Fin n) Q Δ p d u η),
        (∃ k, X.F.ends.unit.val = (Slot.scale X.F k).val) ∧
          Experiment.Price.Intertwined s e X ∧ Experiment.Price.Embedded s X ∧ Prepared hν S f X ∧
          Nonempty (Transport t.result.valid t.result.bound t.gain X) ∧
          X.F.cost = max C₀ (t.gain.a * t.frame.cost) ∧ X.N = {t.tuning with normal := t.result.normal, vacuum := t.result.vacuum} := by
  obtain ⟨δ,hδ,he⟩ := Height.band_eq s.system p
  let d := p+δ/2
  have hd : p < d := by unfold d; linarith
  have hq : d < p+δ := by unfold d; linarith
  have hr : Range Q Δ p d := ⟨hd,p+δ,by linarith,hq,he _ (hd.trans hq).le le_rfl⟩
  obtain ⟨m,hm⟩ := exists_nat_gt d
  let k := m + 20
  let P := (((k+2)*2:ℕ):ℝ)
  have hk : d < (k:ℝ) := hm.trans_le (by exact_mod_cast (Nat.le_add_right m 20))
  have hP : d < P := hk.trans_le (by unfold P; exact_mod_cast (show k ≤ (k+2)*2 by omega))
  let _ := s.system.finite P
  let _ := sector_finite s.system s.orthogonal P
  let e := stdOrthonormalBasis ℝ (low Q Δ P)
  let q := stdOrthonormalBasis ℝ (sector s.system s.orthogonal P)
  obtain ⟨c,hfree,hc⟩ := Grade.paired_selection (m := k) s e q y hν hS hf hw hQ hA hU ha hab hb hβ
    (by unfold k; omega) (hp.trans hd.le) hk
  have hβ' : 1 < (β:ℝ) := by exact_mod_cast hβ
  refine ⟨d,hd,P,hP,inferInstance,_,_,e,q,c,hfree,?_⟩
  filter_upwards [hc,(tendsto_pow_atTop_atTop_of_one_lt hβ').eventually (High.room hP)]
    with j hj hj'
  obtain ⟨w,tw,t,hbook,hends,hcost,ha,hwe,hvw,hsw,hext,hvt,hst,hu₁⟩ := hj
  have hv₀ : ((β:ℝ)^j)^d / ((β:ℝ)^j)^3 * tw.frame.ratio.val^3 = tw.frame.ratio.val^d := by
    rw [tw.ratio,div_mul_cancel₀ _ (pow_pos (pow_pos (one_pos.trans hβ') _) _).ne']
  obtain ⟨X₀,⟨J₀⟩,_⟩ := tw.withPoint.supplied_external 0 hwe (by linarith) hv₀
    (by rw [tw.withPoint.ratio]; exact hj') hr (hd.trans hP).le hu hu' hη
  refine ⟨w,tw.withPoint,t.withPoint,X₀,J₀,hbook,hends,hcost,ha,
    tw.withPoint_rows,hwe,hvw,hsw,t.withPoint_rows,hvt,hst,?_⟩
  intro C₀
  have hv : ((β:ℝ)^j)^d / ((β:ℝ)^j)^3 * t.frame.ratio.val^3 = t.frame.ratio.val^d := by
    rw [t.ratio,div_mul_cancel₀ _ (pow_pos (pow_pos (one_pos.trans hβ') _) _).ne']
  obtain ⟨X,⟨J⟩,hcost,hN,hx⟩ := t.withPoint.supplied_external C₀ hext (by linarith) hv
    (by rw [t.withPoint.ratio]; exact hj') hr (hd.trans hP).le hu hu' hη
  obtain ⟨Y,hi,hf',⟨J'⟩,hF,hN',hK,hα⟩ :=
    Experiment.Price.symmetrized s e X t.withPoint J
  refine ⟨Y,J'.aligned hu₁,hi,hf',?_,⟨J'⟩,
    (congrArg Frame.cost hF).trans hcost,hN'.trans hN⟩
  obtain ⟨D,H,z,hD,hD',hH,hz,hz',he⟩ := hx
  refine ⟨D,H,z,hD,hD'.trans_eq (congrArg Frame.cost hF).symm,hH,hz,?_,?_⟩
  · rw [hα,hF]
    exact hz'
  rw [hK,hF]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
