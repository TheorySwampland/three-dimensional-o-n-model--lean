module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich
import Mathlib.Tactic.Positivity

/-! A local lift of each clipped trace has the same norm bound on the physical space. Products of traces obey the approximation needed for the weak current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Axis.Probe (Letter Traces)
open Planar.Recovery.Plane (space vacuum project vacuum_ae Realization)
open Planar.Recovery.Plane.Embedding (translation)
open Selection.Letter.Packet.Field.Annulus (move)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open NonGaussian.Charge.Truncation (clip clip_eq abs_clip abs_clip_le continuous_clip)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {n : ℕ} {T : Traces hm} {L : Fin n → Letter} {s : Fin n → ℝ} {u v : space Q}

open UniqueCFT.Geometry.Wedge (Motion)
open Planar.Recovery.Plane (norm_vacuum)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {r : ℝ}
    (J : space Q →ₗᵢ[ℂ] H)

def LocalTrace (T : Traces hm) (A : ℝ → VonNeumannAlgebra H) (b : Letter) (r : ℝ) : Prop :=
  ∀ c (hc : 0 < c), ∃ X ∈ A r, IsSelfAdjoint X ∧ ∀ u, X (J u) = J (T.op b hc u)

variable (hΩ : J (vacuum Q) = Ω) (hR : Shift R) (hO : Regions R net Ω A B)

include hΩ hR hO

private theorem trace_norm (hr : 0 < r) (b : Letter) {c : ℝ} (hc : 0 < c)
    {X : H →L[ℂ] H} (hX : X ∈ A r) (hs : IsSelfAdjoint X)
    (h : ∀ u, X (J u) = J (T.op b hc u)) : ‖X‖ ≤ c := by
  have hp (n : ℕ) : ∃ u, (X^n) Ω = J u ∧ ‖u‖ ≤ c^n := by
    induction n with
    | zero =>
      refine ⟨vacuum Q,?_,?_⟩
      · rw [pow_zero,hΩ]; rfl
      · rw [pow_zero,norm_vacuum]
    | succ n ih =>
      obtain ⟨u,hu,hn⟩ := ih
      refine ⟨T.op b hc u,?_,?_⟩
      · rw [pow_succ']
        change X ((X^n) Ω) = _
        rw [hu,h]
      · rw [pow_succ']
        exact ((T.op b hc).le_of_opNorm_le (T.op_norm b hc) _).trans
          (mul_le_mul_of_nonneg_left hn hc.le)
  refine Axis.Transfer.norm_le_of_power_bound hs (hO.outer_dense r hr) hc.le ?_
  rintro _ ⟨Y,hY,rfl⟩
  have hYX : Commute Y X := VonNeumannAlgebra.mem_commutant_iff.mp
    (hO.apart _ hr hX) Y (hR.time_group.mem_of_smooth hY)
  refine ⟨‖Y‖,norm_nonneg _,fun n => ?_⟩
  obtain ⟨u,hu,hn⟩ := hp n
  change ‖(X^n * Y) Ω‖ ≤ _
  rw [← (hYX.pow_right n).eq]
  change ‖Y ((X^n) Ω)‖ ≤ _
  rw [hu]
  exact (Y.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((J.norm_map u).le.trans hn) (norm_nonneg _))

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

theorem clips (hr : 0 < r) {b : Letter} (h : LocalTrace J T A b r)
    {m : ℕ} {L' : Fin m → Letter} {t : Fin m → ℝ}
    (hu : Reads T L s u) (hv : Reads T L' t v) :
    Passage.Clips A r (J u) (J v) (actor J T b (J u)) (actor J T b (J v)) := by
  obtain ⟨C,hC,h₁⟩ := (Reads.prefix hν hS hp hQ hu b).2
  obtain ⟨D,_,h₂⟩ := (Reads.prefix hν hS hp hQ hv b).2
  refine ⟨max C D,hC.trans (le_max_left _ _),fun d hd => ?_⟩
  have hc := inv_pos.mpr (Real.sqrt_pos.mpr hd)
  obtain ⟨X,hX,hs,hx⟩ := h _ hc
  have hnorm := trace_norm J hΩ hR hO hr b hc hX hs hx
  refine ⟨X,hX,hs,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left hnorm hd.le).trans_eq ?_
    rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hd).ne',← pow_two,Real.sq_sqrt hd.le]
  · rw [actor_apply,hx,← map_sub,J.norm_map,norm_sub_rev]
    have hb := h₁ _ hc
    rw [inv_inv,show (8:ℕ) = 2*4 by decide,pow_mul,Real.sq_sqrt hd.le] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  · rw [actor_apply,hx,← map_sub,J.norm_map,norm_sub_rev]
    have hb := h₂ _ hc
    rw [inv_inv,show (8:ℕ) = 2*4 by decide,pow_mul,Real.sq_sqrt hd.le] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic
