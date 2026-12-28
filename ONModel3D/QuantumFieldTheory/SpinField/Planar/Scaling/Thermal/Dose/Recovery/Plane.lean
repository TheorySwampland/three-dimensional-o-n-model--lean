module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.RankTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Standard

/-! Recover the full physical input from common-plane readings.
For transport alone one can limit the positive source tests to
charges at or below the detected thermal energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open Mirror (Image Packet)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

def Plane (ν : Collision.State) (S : LatticeFamily) (p : RealTest)
    (cut : ℝ → ℝ → Prop) : Prop :=
  ∀ (n : ℕ → ℕ) (Q : FieldLaw 2) (Δ e : ℝ) (h : Realizes ν S p n Q),
    Bond.Detected Q Δ e →
    ∀ r X Y, Packet ν (e+1) n r X → Packet ν (e+1) n r Y →
    ∃ v : ℕ → ℕ, ∃ hv : StrictMono v, ∃ I : Image ν (n ∘ v) (X ∘ v) (Y ∘ v),
      Neutral.Tested I.P I.vacuum Q Δ e ∧
      ∀ χ, cut e (I.P.bottom χ) → Charged (restrict h hv) Δ (I.P.bottom χ)

variable (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
include hν hp hb ht

theorem physical (ha : Plane ν S p (fun _ d => d < 3)) : Fourth.Physical ν S p := by
  intro n hn Q Δ e hstrict hQ hd r X Y hx hy
  let h : Realizes ν S p n Q := ⟨hstrict,hn,hQ⟩
  obtain ⟨v,hv,I,hg,hc⟩ := ha n Q Δ e h hd r X Y hx hy
  exact ⟨v,hv,I,hg.rank hν hp hb ht (restrict h hv) hd,
    fun χ hu => (hc χ hu).read hν hp hb ht hd hu.le⟩

theorem reads (ha : Plane ν S p (fun e d => d ≤ e)) :
    Mirror.Reads ν S p (Set.Ioo 1 (11/4)) 1 0 := by
  intro n hn Q e hstrict hQ _ hs r X Y hx hy
  let h : Realizes ν S p n Q := ⟨hstrict,hn,hQ⟩
  obtain ⟨Δ,e',hd,_,_,_,_,hs',_⟩ := hb.joint hν hp hstrict hQ
  have he : e = e' := neg_injective ((Real.strictMono_rpow_of_base_gt_one one_lt_two).injective
    (tendsto_nhds_unique (hs 2 zero_lt_two) (hs' 2 zero_lt_two)))
  subst e'
  obtain ⟨v,hv,I,hg,hc⟩ := ha n Q Δ e h hd r X Y hx hy
  refine ⟨v,hv,I,?_⟩
  rw [add_zero]
  refine ⟨fun χ => ?_,hg.rank hν hp hb ht (restrict h hv) hd⟩
  by_contra! hlow
  exact hlow.not_gt ((hc χ hlow).excludes hν hp hb ht hd)

theorem transport (ha : Plane ν S p (fun e d => d ≤ e)) :
    ∃ k C, 0 < C ∧ Transport.Flow ν k C := by
  obtain ⟨L,hL,_,_,hK,hM,hp'⟩ := Length.Remote.peaks ht
  exact Budget.flow hν hS hp (hb.onClusters hν hp) (fun _ he => he.2) ht
    (reads hν hp hb ht ha) hp' hK.le hM (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
