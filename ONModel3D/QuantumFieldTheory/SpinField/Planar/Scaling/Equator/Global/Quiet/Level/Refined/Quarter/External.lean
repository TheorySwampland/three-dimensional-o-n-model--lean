module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Centering
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exterior density gives a square moment for each sign
and an even error proportional to the reflected covariance.
All constants depend only on the common norm ball and the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open Critical Critical.Interaction Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Recovery.Plane (space project mirror_preserving vacuum future)
open Critical.Rotation (Plane)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {ψ : Plane → ℝ} {c σ Δ s : ℝ} {X Y : Lp ℝ 2 Q.toMeasure} {N : ℕ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

open UniqueCFT.Modular (Cyclic standard)
open Fan (rotated total cap)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H} {Ω : H} {l : ℝ}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω} {U : Fin N → Lp ℝ 2 Q.toMeasure}

open Level.Even (Positive)
open Recovery.Strong.Magnetic (info)
variable {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ} {B : ℝ}

structure Control (M : VonNeumannAlgebra H) (Ω x y : H) (C ε : ℝ) : Prop where
  plus : Square M Ω x C
  minus : Square M Ω y C
  both : Even M Ω x y ε

def reflection (X : Lp ℝ 2 Q.toMeasure) :=
  ∫ w, X w * X (zeroMirror w) ∂Q.toMeasure

theorem signs (a : Approx M j ht σ X) (hσ : 0 < σ) (hΩ : j (vacuum Q) = Ω)
    (he : AngleReach j (standard h h') ht) (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hp : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hm : MemLp (fun w => exp (-X w)) 2 Q.toMeasure)
    (h₁ : MemLp (fun w => exp (turn ht hr X w)) 2 Q.toMeasure)
    (h₂ : MemLp (fun w => exp (-turn ht hr X w)) 2 Q.toMeasure) :
    Pairs h h' (j (expVector hp)) (j (expVector h₁)) 1 ∧
    Pairs h h' (j (expVector hm)) (j (expVector h₂)) 1 := by
  have hf : ⇑(-X) =ᵐ[Q.toMeasure] fun w => -X w := Lp.coeFn_neg X
  have hg : ⇑(turn ht hr (-X)) =ᵐ[Q.toMeasure] fun w => -turn ht hr X w := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  have hv : MemLp (fun w => exp ((-X : Lp ℝ 2 Q.toMeasure) w)) 2 Q.toMeasure :=
    hm.ae_eq (hf.symm.fun_comp exp)
  have hw : MemLp (fun w => exp (turn ht hr (-X) w)) 2 Q.toMeasure :=
    h₂.ae_eq (hg.symm.fun_comp exp)
  refine ⟨a.reads (hr := hr) hσ hΩ he hp h₁,?_⟩
  rw [← expVector_congr hv hm hf,← expVector_congr hw h₂ hg]
  exact (a.neg hr).reads (hr := hr) hσ hΩ he hv hw

theorem external (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hg : FirstZero.RegularLaw (Q.map fun w => c • w)) (hB : 0 < B)
    (hj : j (vacuum Q) = Ω) (hΩ : ‖Ω‖ = 1)
    (he : AngleReach j (standard h h') ht) (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Lp ℝ 2 Q.toMeasure} {σ : ℝ}, Approx M j ht σ X → 0 < σ →
      Positive hu X → ‖turn ht hr X‖ ≤ B →
      AEStronglyMeasurable[info future] (⇑(turn ht hr X)) Q.toMeasure →
      ∀ (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
        (hy : MemLp (fun w => exp (-X w)) 2 Q.toMeasure), 1 ≤ ‖expVector hx‖ →
      Control M Ω (j (fieldSource hx)) (j (fieldSource hy)) (2*bound (B+1))
        (C*reflection (turn ht hr X)) := by
  obtain ⟨C,hC,hc⟩ := Level.Even.centered hν hS hp hQ hu hg hB
  obtain ⟨_,_,hl⟩ := hQ
  have hk := Level.Even.Sign.keeps hν hS hl
  refine ⟨2*C,by positivity,?_⟩
  intro X σ a hσ hX hn hf hx hy hb
  let Y := turn ht hr X
  have hu' := hX.turn ht hr
  have hv := tame hu' hB hn hg
  have hb' : 0 < B+1 := by positivity
  have hw : Tame Q.toMeasure rate (B+1) (fun w => -Y w) :=
    (Polar.tame_neg hv).congr (Lp.coeFn_neg Y)
  have h₁ := hv.exp_mem rate_pos hb'
  have h₂ := hw.exp_mem rate_pos hb'
  obtain ⟨p₁,p₂⟩ := signs a hσ hj he hr hx hy h₁ h₂
  have hnorm := norm_equal hX hk hx hy
  have hp := zero_lt_one.trans_le hb
  have hm := one_le_pow₀ hb (n := 2)
  have p₃ : Pairs h h' (j (fieldSource hx)) (j (expVector h₁)) (‖expVector hx‖^2) := by
    rw [fieldSource,map_smul]
    exact p₁.normalize hp
  have p₄ : Pairs h h' (j (fieldSource hy)) (j (expVector h₂)) (‖expVector hx‖^2) := by
    rw [fieldSource,map_smul,hnorm]
    exact p₂.normalize hp
  refine ⟨p₃.square hm ((j.norm_map _).trans_le (norm_bound hb' hv h₁)),
    p₄.square hm ((j.norm_map _).trans_le (norm_bound hb' hw h₂)),?_⟩
  rw [mul_assoc]
  apply p₃.centered p₄ hΩ ((j.norm_map _).trans (fieldSource_norm hx hp))
    ((j.norm_map _).trans (fieldSource_norm hy (hp.trans_eq hnorm.symm))) hm
    (d := ∫ w, cosh (Y w) ∂Q.toMeasure)
  rw [← hj,← map_add,← map_smul,← map_smul,← map_sub,j.norm_map]
  exact hc hu' hn hf h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
