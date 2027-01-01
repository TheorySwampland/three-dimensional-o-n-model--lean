module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Answer
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Response

/-! Evaluate the unit drift on the standard pair and the correction on every diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J : Type} [MeasurableSpace κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    {N : Tuning κ} (A : Motor F N r o)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (ha : Room.Ample F N F.bound) (hf : Fit F)

variable [Fintype κ] [DiscreteMeasurableSpace κ]

open Motor (standard)

local notation "R₀" => Separated.Quotient D M
local notation "A₀" => result D M π T u x
local notation "Z₀" => word D M π o u x
local notation "X₀" => row (R := R₀) π T (read o u x D M A.drift)
local notation "C₀" => (N.apart/F.long:ℝ)
local notation "B₀" => π (read o u x D M A.link ())

def normal_read (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone) :=
  row (R := R₀) π T (fun i => read o u x D M A.near (.inr 0,0,i))

include ha

theorem drift_form (i : Fin r) (W : Family → ℝ) :
    A.drift.form W i =
      1/2 * ((A.link.form W ())^2 * A.raw.form W (standard F N,i)) -
        C₀ * A.near.form W (.inr 0,0,i) := by
  rw [Motor.drift,Symbol.sum]
  dsimp only
  rw [Fintype.sum_bool]
  let E := A.raw.pull (fun j : Fin r => (standard F N,j)) .of_discrete
  change (F.scale E Weight.one (fun _ => 1/2) measurable_const).form W i *
      (A.link.form W () * A.link.form W ()) +
    A.near.form W (.inr 0,0,i) * (-C₀) = _
  rw [paid W E Weight.one (fun _ => 1/2) measurable_const i (ha.standard_price A i)]
  change 1/2 * A.raw.form W (standard F N,i) * _ + _ = _
  ring

include hx h₀

set_option maxHeartbeats 1100000 in
theorem drift_entry (i : Fin r) :
    π (read o u x D M A.drift i) =
      (1/2:ℝ) • ((B₀)^2 * π (read o u x D M A.raw (standard F N,i))) -
        C₀ • π (read o u x D M A.near (.inr 0,0,i)) := by
  let a := scalar o u x A.link ()
  let f := scalar o u x A.raw (standard F N,i)
  let g := scalar o u x A.near (.inr 0,0,i)
  have hs : AnalyticAt ℝ a 0 := analytic o u hx h₀ _ _
  have hf : AnalyticAt ℝ f 0 := analytic o u hx h₀ _ _
  have hg : AnalyticAt ℝ g 0 := analytic o u hx h₀ _ _
  have he : scalar o u x A.drift i =
      fun z => 1/2 * ((a z * a z) * f z) - C₀ * g z := by
    funext z
    exact (drift_form A ha i (chart o u x z)).trans (by rw [pow_two]; rfl)
  have h₁ : AnalyticAt ℝ (fun z => 1/2 * ((a z * a z) * f z)) 0 :=
    analyticAt_const.mul ((hs.mul hs).mul hf)
  have h₂ : AnalyticAt ℝ (fun z => C₀ * g z) 0 := analyticAt_const.mul hg
  have h₃ : AnalyticAt ℝ (fun z => a z * a z) 0 := hs.mul hs
  have h₄ : AnalyticAt ℝ (fun z => (a z * a z) * f z) 0 := h₃.mul hf
  have h₅ : AnalyticAt ℝ (fun _ : Fin r → ℝ => (1/2:ℝ)) 0 := analyticAt_const
  have h₆ : AnalyticAt ℝ (fun _ : Fin r → ℝ => C₀) 0 := analyticAt_const
  rw [read,he,Slot.Grid.sub D M h₁ h₂,sample_mul D M h₅ h₄,
    sample_mul D M h₃ hf,sample_mul D M hs hs,sample_mul D M h₆ hg,
    sample_const,sample_const]
  simp only [map_sub,map_mul,map_smul,map_one,smul_mul_assoc,one_mul,pow_two]
  rfl

theorem drift :
    X₀ = (1/2:ℝ) • ((B₀)^2 * A₀ A.raw (standard F N)) - C₀ • normal_read D M π T A u x := by
  simp only [normal_read,result,row,drift_entry D M π A hx h₀ ha,sub_mul,Finset.sum_sub_distrib,
    Finset.smul_sum,Finset.mul_sum,smul_mul_assoc,mul_assoc]

theorem answer (p : Hulled) :
    A₀ A.answer p = A₀ A.raw p + (-(pointCount p.1:ℝ)) • (Z₀ p.1 * X₀) := by
  erw [Motor.answer,result_sum D M π T hx h₀,Fintype.sum_bool]
  refine congrArg₂ (· + ·) rfl ?_
  let v := A.drift.pull (Prod.snd : Hulled × Fin r → Fin r) measurable_snd
  refine result_product D M π T hx h₀ _ p v p (-(pointCount p.1:ℝ))
    (Mark.datum_analytic o u hx p.1) ?_
  intro i z
  exact paid (chart o u x z) _ _ _ _ _ (ha.drift (p,i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
