module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Critical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Detector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! It suffices to represent one null lattice packet and the
actual centered bond. The packet estimates are available at every
positive slack before the physical spectrum is read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open Mirror (Image Packet)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

open Stress.Fixed
open Selection.Threshold (Fiber)

abbrev Comparison := ∀ P : Fiber.{0,0}, P.E → FieldLaw 2 → ℝ → ℝ → Prop

def Recorded (ν : Collision.State) (S : LatticeFamily) (p : RealTest)
    (R : Comparison) : Prop :=
  ∀ (n : ℕ → ℕ) (Q : FieldLaw 2) (Δ e : ℝ) (h : Realizes ν S p n Q),
    Bond.Detected Q Δ e →
    ∀ r X, (∀ α > (0:ℝ), Packet ν (e+α) n r X) → (∀ i, Scalar.meter ν (n i) (X i) = 0) →
    ∃ v : ℕ → ℕ, ∃ hv : StrictMono v, ∃ I : Image ν (n ∘ v) (X ∘ v)
      (fun i => Mirror.bond ν (n (v i))),
      R I.P I.vacuum Q Δ e ∧
      ∀ χ, I.P.bottom χ ≤ e → Refined (restrict h hv) Δ (I.P.bottom χ)

def Reference (ν : Collision.State) (S : LatticeFamily) (p : RealTest) : Prop :=
  Recorded ν S p Neutral.Projected

theorem Recorded.eliminates {R : Comparison} (ha : Recorded ν S p R)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    (hr : ∀ {P : Fiber.{0,0}} {Ω : P.E} {Q : FieldLaw 2} {Δ e : ℝ} {u : ℕ → ℕ},
      R P Ω Q Δ e → Realizes ν S p u Q → Bond.Detected Q Δ e →
        Module.finrank ℝ (Mirror.singlet P Ω e) ≤ 1) :
    Budget.Eliminates ν := by
  by_contra h
  have ht := Current.bounded_twist
  obtain ⟨k,C,U,L,hb'⟩ := Scalar.bound hν hS hp (hb.onClusters hν hp) (fun _ he => he.2) ht
  obtain ⟨δ,hδ,hbad⟩ := Budget.failure hν hb' h
  choose r n X h using hbad
  have hp' (i) : i+1 ≤ n i := (Nat.le_mul_of_pos_right _ (by
    have := (h i).start
    omega)).trans (h i).large
  obtain ⟨u,hu,hn⟩ := strictMono_subseq_of_id_le (u := n)
    (fun i => (Nat.le_succ _).trans (hp' i))
  have hn' (i) : 0 < (n ∘ u) i := (Nat.succ_pos _).trans_le (hp' _)
  obtain ⟨v,Q,hv,hQ,_⟩ := probe_extract hν hS hp (vanishing_reciprocal hn hn')
  let z : Realizes ν S p ((n ∘ u) ∘ v) Q := ⟨hn.comp hv,fun i => hn' (v i),hQ⟩
  obtain ⟨Δ,e,hd,_,_,_,_,hs,_⟩ := hb.joint hν hp z.strict z.limit
  have hx := Budget.packets h (hu.comp hv) (hn.comp hv) hs
  obtain ⟨w,hw,I,hpr,hc⟩ := ha _ Q Δ e z hd _ _ hx (fun i => (h (u (v i))).null)
  have hg : Mirror.Gap I.P I.vacuum e := by
    refine ⟨fun χ => ?_,hr hpr (restrict z hw) hd⟩
    by_contra! hlow
    exact hlow.not_gt ((hc χ hlow).excludes hν hp hb ht hd)
  obtain ⟨α,ha',hg'⟩ := hg.widen
  have hx' := hx α ha'
  have hy' := hx'.reference hν ha' hb' hs
  exact I.contradiction (e := e) hν ht hg' (hx'.reindex hw) (hy'.reindex hw)
    (fun t ht' => (hs t ht').comp hw.tendsto_atTop)
    (fun i => (h (u (v (w i)))).null) hδ (fun i => (h (u (v (w i)))).lower)

theorem Reference.eliminates (ha : Reference ν S p)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p) :
    Budget.Eliminates ν :=
  Recorded.eliminates (R := Neutral.Projected) ha hν hp hb fun ht h hd =>
    ht.rank hν hp hb Current.bounded_twist h hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
