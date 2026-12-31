module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The two signs have the same normalization on every
nonnegative reading, before inserting it into the physical net.
Bound the projected vectors uniformly on an L² ball. -/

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
open Level.Even.Sign (antipode)
variable {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ} {B : ℝ}

theorem negative (a : Positive hu X) (k : Keeps Q antipode) :
    ⇑X ∘ antipode =ᵐ[Q.toMeasure] fun w => -X w := by
  obtain ⟨f,_,hf⟩ := a
  obtain ⟨i,_,hi⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have ha := ae_all_iff.mpr fun n : ℕ => reading_ae hu (f (i n))
  filter_upwards [hi,k.preserving.quasiMeasurePreserving.ae hi,ha,
    k.preserving.quasiMeasurePreserving.ae ha] with w h₁ h₂ h₃ h₄
  refine tendsto_nhds_unique h₂ (h₁.neg.congr fun n => ?_)
  rw [h₃ n,h₄ n]
  change -(c*w (componentTest 0 (f (i n)))) = c*(-w (componentTest 0 (f (i n))))
  rw [mul_neg]

theorem norm_equal (a : Positive hu X) (k : Keeps Q antipode)
    (hp : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hn : MemLp (fun w => exp (-X w)) 2 Q.toMeasure) :
    ‖expVector hn‖ = ‖expVector hp‖ := by
  have he : k.lift (Level.lift hp) = Level.lift hn := by
    refine Lp.ext ?_
    filter_upwards [k.lift_ae (Level.lift hp),k.preserving.quasiMeasurePreserving.ae_eq_comp (lift_ae hp),
      lift_ae hn,negative a k] with w h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃]
    exact congrArg (fun z : ℝ => (exp z:ℂ)) h₄
  have hh : k.act (expVector hp) = expVector hn := by rw [expVector,k.act_project,he,expVector]
  rw [← hh,LinearIsometry.norm_map]

theorem tame (a : Positive hu X) (hB : 0 < B) (hb : ‖X‖ ≤ B)
    (hg : FirstZero.RegularLaw (Q.map fun w => c • w)) :
    Tame Q.toMeasure rate (B+1) X := by
  obtain ⟨f,hf,hl⟩ := a.compact
  refine (Polar.tame_closed Q _).mem_of_tendsto hl ?_
  filter_upwards [hl.norm.eventually_le_const (by linarith only [hb] : ‖X‖ < B+1)] with n hn
  exact Level.Even.tame_reading hu hg (by positivity) (hf n) hn

def bound (σ : ℝ) := Real.sqrt (2*exp (2^2*σ^2/(4*rate)))

theorem norm_bound {Z : Field 2 → ℝ} (hσ : 0 < σ) (hZ : Tame Q.toMeasure rate σ Z)
    (he : MemLp (fun w => exp (Z w)) 2 Q.toMeasure) : ‖expVector he‖ ≤ bound σ := by
  have hh := hZ.exp_abs rate_pos hσ 2
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  refine (project_norm_le he).trans ((integral_mono he.integrable_sq hh.1 (fun w => ?_)).trans hh.2)
  rw [sq,← exp_add,two_mul]
  exact exp_le_exp.mpr (add_le_add (le_abs_self _) (le_abs_self _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
