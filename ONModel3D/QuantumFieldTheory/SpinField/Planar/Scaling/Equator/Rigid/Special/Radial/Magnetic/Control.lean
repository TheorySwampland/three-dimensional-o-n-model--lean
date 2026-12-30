module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Word

/-! One positive time interval controls a plane trace uniformly in its truncation. -/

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

private theorem clipped_square {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |clip c x ^ 2| ≤ c ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip hc.le _) _

private def square (T : Traces hm) (b : Letter) {c : ℝ} (hc : 0 < c) :
    Axis.Margin.Sequence.Reading Q zeroRecord where
  value ω := clip c (T.read b.color b.level b.point.2 ω) ^ 2
  measurable := (((continuous_clip c).pow 2).measurable.comp
    (T.measurable b.color b.level b.point.2)).aestronglyMeasurable
  bounded := ⟨c^2,.of_forall fun _ => clipped_square hc _⟩

theorem op_apply (T : Traces hm) (b : Letter) {c : ℝ} (hc : 0 < c) (x : space Q) :
    ⇑(T.op b hc x).val =ᵐ[Q.toMeasure]
      fun ω => (clip c (T.read b.color b.level b.point.2 ω) : ℂ) * x.val ω :=
  (T.observation b hc).multiplier_apply x

private theorem square_mul (T : Traces hm) (b : Letter) {c : ℝ} (hc : 0 < c) :
    (square T b hc).multiplier = T.op b hc * T.op b hc := by
  ext x : 1
  apply Subtype.ext
  change _ = (T.op b hc (T.op b hc x)).val
  apply Lp.ext
  filter_upwards [(square T b hc).multiplier_apply x,op_apply T b hc (T.op b hc x),
    op_apply T b hc x] with ω h₁ h₂ h₃
  rw [h₁,h₂,h₃,← mul_assoc,← Complex.ofReal_mul,← pow_two]
  rfl

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {U : Ultrafilter ℕ}
    {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

local notation "P" => fun d : ℝ => translation hν hS ha hl (Pi.single 0 d)

include r hn hu hv ht he hp hQ

theorem heated_bound (T : Traces hm) (b : Letter) {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    ‖T.op b hc * P d‖ ≤ Real.sqrt (Axis.Probe.rate Q b.plane d) := by
  have hw := Axis.Probe.absolute_moments hν hS ha hl hp hQ b.plane_nonneg hd hm
    b.plane_smooth b.plane_compact (T.limit b.color b.level b.point.2)
    (T.real b.color b.level b.point.2) ((continuous_clip c).pow 2) (clipped_square hc)
    zero_le_one (fun x => by
      rw [Pi.pow_apply,abs_pow,one_mul,← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le hc.le _) _)
  simp only [one_mul] at hw
  have hR := Axis.Probe.rate_nonneg hν hS hp hQ b.plane_nonneg hd
  have h := Axis.Transfer.plane_sandwich_norm r hν hS ha hl hn hu hv ht he hd hR
    (square T b hc) hw
  have hP := Axis.Transfer.plane_heat_selfAdjoint r hν hS ha hl hn hu hv ht he hd
  rw [square_mul,mul_assoc (P d),mul_assoc] at h
  apply Real.le_sqrt_of_sq_le
  rw [pow_two]
  refine (ContinuousLinearMap.norm_adjoint_comp_self (T.op b hc * P d)).symm.le.trans ?_
  have hB : (T.op b hc).adjoint = T.op b hc := (T.op_self b hc).star_eq
  have hD : (P d).adjoint = P d := hP.star_eq
  change ‖(T.op b hc ∘L P d).adjoint ∘L (T.op b hc ∘L P d)‖ ≤ _
  rw [ContinuousLinearMap.adjoint_comp,hD,hB]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic
