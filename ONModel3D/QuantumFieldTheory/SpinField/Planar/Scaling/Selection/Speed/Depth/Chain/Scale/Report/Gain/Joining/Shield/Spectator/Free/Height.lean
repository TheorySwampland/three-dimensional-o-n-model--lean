module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.FreeCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Embedding
import Mathlib.Tactic.Linarith

/-! Choose the point rows before constructing the supply. Symmetrizing the whole band then preserves the kit, normal row, charge and observation bounds. -/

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

theorem external_height {U : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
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
        (t : Grade.Template s e q y a b A β j c w (((β:ℝ)^j)^d / ((β:ℝ)^j)^3)),
      Fit {t.frame with protect := U} ∧ Room.Margins {t.frame with protect := U} t.tuning ∧
      t.PointRows ∧ t.spacious ∧
      ∀ C₀ : ℝ, ∃ (X : Supply (Fin n) Q Δ p d u η),
        Fit {X.F with protect := U} ∧ t.PointRows ∧ t.spacious ∧ (∃ k, X.F.ends.unit.val = (Slot.scale X.F k).val) ∧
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
  obtain ⟨c,hfree,hc⟩ := Grade.external_selection (m := k) s e q y hν hS hf hw hQ hA hU ha hab hb hβ
    (by unfold k; omega) (hp.trans hd.le) hk
  have hβ' : 1 < (β:ℝ) := by exact_mod_cast hβ
  refine ⟨d,hd,P,hP,inferInstance,_,_,e,q,c,hfree,?_⟩
  filter_upwards [hc,(tendsto_pow_atTop_atTop_of_one_lt hβ').eventually (High.room hP)]
    with j hj hj'
  obtain ⟨w,t,hext,hreserve,hmarg,hsp,ha⟩ := hj
  refine ⟨w,t.withPoint,hreserve,hmarg,t.withPoint_rows,hsp,?_⟩
  intro C₀
  have hv : ((β:ℝ)^j)^d / ((β:ℝ)^j)^3 * t.frame.ratio.val^3 = t.frame.ratio.val^d := by
    rw [t.ratio,div_mul_cancel₀ _ (pow_pos (pow_pos (one_pos.trans hβ') _) _).ne']
  obtain ⟨X,⟨J⟩,hcost,hN,hx⟩ := t.withPoint.supplied_external C₀ hext (by linarith) hv
    (by rw [t.withPoint.ratio]; exact hj') hr (hd.trans hP).le hu hu' hη
  obtain ⟨Y,hi,hf',⟨J'⟩,hF,hN',hK,hα⟩ :=
    Experiment.Price.symmetrized s e X t.withPoint J
  have hwide : Fit {Y.F with protect := U} :=
    Fit.same_ends (F := t.frame) (G := Y.F) hreserve J'.period J'.long J'.ends
  refine ⟨Y,hwide,t.withPoint_rows,hsp,J'.aligned ha,hi,hf',?_,⟨J'⟩,
    (congrArg Frame.cost hF).trans hcost,hN'.trans hN⟩
  obtain ⟨D,H,z,hD,hD',hH,hz,hz',he⟩ := hx
  refine ⟨D,H,z,hD,hD'.trans_eq (congrArg Frame.cost hF).symm,hH,hz,?_,?_⟩
  · rw [hα,hF]
    exact hz'
  rw [hK,hF]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
