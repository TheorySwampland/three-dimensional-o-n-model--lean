module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Companion
import Mathlib.Tactic.Linarith

/-! Choose the low supply jointly with the large-protection template,
leaving its cost free until registration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Filter Network Network.Flow Critical NonGaussian
open Network.Eliminate (low Label)
open Letter.Period.Magnetic.Placement (loss)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport paired_height)
open scoped Classical

variable {Q : FieldLaw 2} {Δ σ A U u : ℝ} {η : Wide} {β r : ℕ}
    {ν : Collision.State} {S : LatticeFamily} {ψ : RealTest}
    (sp : Spectrum Q Δ)
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3))
    [FiniteDimensional ℝ (low Q Δ 3)]

set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

theorem paired_table {κ : Type} {F : Frame κ} {w : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : ψ ≠ 0)
    (hw : Equator.Rigid.Measured ν S ψ) (hQ : Q ∈ clusterLaws ν S ψ)
    (hA : 4096 ≤ A) (hU : A ≤ U) (hβ : 1 < β)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hw₀ : 0 < w) (hw₁ : w < u)
    (hη : η.val ≤ 1/10) (hσ : 0 < σ) (hs : Δ+4*σ < 3/2)
    (hl : low Q Δ (Δ+4*σ) = low Q Δ Δ) (hF : loss F η.val ≤ σ) :
    let a := Mobius.Table.unit/4
    let b := Mobius.Table.unit/2
    ∃ d > (3:ℝ), ∃ P : ℝ, d < P ∧ Supply.Gap σ Q Δ d ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ P))
      (q : OrthonormalBasis (Fin l) ℝ (sector sp.system sp.orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), ∀ᶠ j : ℕ in atTop, 12 ≤ j ∧
      ∃ (v : Fin n → Mobius.Table.Outside →₀ ℝ)
        (t : Grade.Template sp e q y a b A β j c v (((β:ℝ)^j)^d / ((β:ℝ)^j)^3)),
      Fit {t.frame with protect := U} ∧ t.PointRows ∧ t.spacious ∧
      Nonempty (Companion t d u η U) ∧
      ∃ (X : Supply (Fin n) Q Δ 3 d u η)
        (_ : Transport t.result.valid t.result.bound t.gain X)
        (kit : Atlas.Column.Kit X.F u Δ η),
        kit.σ = σ ∧ kit.q = w ∧ Nonempty (Atlas.Column.Selected X kit) := by
  intro a b
  have ha : 0 < a := by unfold a Mobius.Table.unit; norm_num
  have hab : a < b := by unfold a b Mobius.Table.unit; norm_num
  have hL := hA.trans hU
  have hlarge := hU.trans (protection_le hL hβ)
  obtain ⟨d,hd,P,hP,hP',n,l,e,q,c,_,hc⟩ := paired_height sp y hν hS hf hw hQ
    (le_refl (3:ℝ)) hA hlarge hβ ha hab le_rfl hu hu' hη
  refine ⟨d,hd,P,hP,⟨hσ,by linarith only [hs,hσ,hd],hl⟩,hP',n,l,e,q,c,?_⟩
  have hβ' : 1 < (β:ℝ) := by exact_mod_cast hβ
  filter_upwards [hc,eventually_ge_atTop 12,
    (tendsto_pow_atTop_atTop_of_one_lt hβ').eventually (eventually_ge_atTop F.ratio.val)]
    with j hj hj' hs'
  obtain ⟨v,t,t',X,J,hbook,he,hcost,hgain,hp,hvac,ht,hpt,hv',ht',hfund⟩ := hj
  have hfund' : ∀ C₀ : ℝ, ∃ X' : Supply (Fin n) Q Δ 3 d u η, C₀ ≤ X'.F.cost ∧
      Nonempty (Transport t'.result.valid t'.result.bound t'.gain X') := by
    intro C₀
    obtain ⟨X',_,_,_,_,hJ,hC,_⟩ := hfund C₀
    exact ⟨X',(le_max_left ..).trans_eq hC.symm,hJ⟩
  let p : Companion t d u η U :=
    ⟨t',hbook,he,hcost,hgain,hvac,hpt,hv',ht',hfund'⟩
  refine ⟨hj',v,t,p.fit hL hβ,hp,ht,⟨p⟩,X,J,?_⟩
  have he : F.ratio.val ≤ X.F.ratio.val := by
    change F.ratio.val ≤ X.F.period^X.F.long
    rw [J.long,J.period,t.long,t.period]
    exact hs'
  have hσ' : loss X.F η.val ≤ σ :=
    (Chain.Scale.Cap.Physical.loss_le η.nonneg he).trans hF
  obtain ⟨G⟩ := Letter.Period.Magnetic.Initial.layout X.h.fit.one X.h.upper hw₀ hw₁
  let kit := Atlas.Column.layer X sp G hσ hs hσ'
  exact ⟨kit,rfl,rfl,Atlas.Column.available X kit⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
