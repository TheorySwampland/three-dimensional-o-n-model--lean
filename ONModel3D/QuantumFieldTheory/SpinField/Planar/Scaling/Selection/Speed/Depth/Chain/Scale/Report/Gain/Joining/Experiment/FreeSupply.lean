module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Preserved

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FreeHeight

/-! Obtain a protected high supply while keeping the same tie-free book for every sufficiently large period power. -/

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

theorem free_aligned_height [FiniteDimensional ℝ (low Q Δ p)]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    (hp : 3 ≤ p) (hA : 4096 ≤ A) (hβ : 1 < β)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ Mobius.Table.unit/2)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hη : η.val ≤ 1/10) :
    ∃ d > p, ∃ P : ℝ, d < P ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ P))
      (q : OrthonormalBasis (Fin l) ℝ (sector s.system s.orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), freeBook s e c ∧ ∀ᶠ j : ℕ in atTop,
      ∃ (w : Fin n → Mobius.Table.Outside →₀ ℝ)
        (t : Grade.Template s e q y a b A β j c w (((β:ℝ)^j)^d / ((β:ℝ)^j)^3))
        (X : Supply (Fin n) Q Δ p d u η),
        t.spacious ∧ (∃ k, X.F.ends.unit.val = (Slot.scale X.F k).val) ∧
          Nonempty (Transport t.result.valid t.result.bound t.gain X) := by
  obtain ⟨δ,hδ,he⟩ := Height.band_eq s.system p
  let d := p+δ/2
  have hd : p < d := by unfold d; linarith
  have hq : d < p+δ := by unfold d; linarith
  have hr : Range Q Δ p d := ⟨hd,p+δ,by linarith,hq,he _ (hd.trans hq).le le_rfl⟩
  obtain ⟨P,hP,hfin,n,l,e,q,c,hfree,hc⟩ :=
    Grade.free_aligned_height s y hν hS hf hw hQ hA ha hab hb hβ (hp.trans hd.le)
  have hβ' : 1 < (β:ℝ) := by exact_mod_cast hβ
  refine ⟨d,hd,P,hP,hfin,n,l,e,q,c,hfree,?_⟩
  filter_upwards [hc,(tendsto_pow_atTop_atTop_of_one_lt hβ').eventually (High.room hP)]
    with j hj hj'
  obtain ⟨w,t,hsp,ha⟩ := hj
  have hv : ((β:ℝ)^j)^d / ((β:ℝ)^j)^3 * t.frame.ratio.val^3 = t.frame.ratio.val^d := by
    rw [t.ratio,div_mul_cancel₀ _ (pow_pos (pow_pos (one_pos.trans hβ') _) _).ne']
  obtain ⟨X,⟨J⟩⟩ := t.supplied (by linarith) hv (by rw [t.ratio]; exact hj')
    hr (hd.trans hP).le hu hu' hη
  exact ⟨w,t,X,hsp,J.aligned ha,⟨J⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
