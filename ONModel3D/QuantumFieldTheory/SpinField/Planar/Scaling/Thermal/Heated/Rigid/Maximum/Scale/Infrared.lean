module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Scale.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Row.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Vanish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Limit.Level

/-! An infrared realization of a diverging sequence contradicts any surviving separated pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Run

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open Rigid.Local (Flip)
open Rigid.Local.Flip (act zero zero_act)
variable {ν : Collision.State} {L : ℕ}

variable (s : Run ν)

open Truncate.IR (Scale Regularity)
open Truncate (RadialData)

def Realized (S : LatticeFamily) : Prop :=
  ∃ (Q : FieldLaw 2) (Δ : ℝ) (M : Scale S Q Δ), M.u = s.R ∧ M.β = s.seq.β ∧
    M.law = s.seq.law ∧ ∃ μ, ∃ r : Bond.Radial Q Δ μ, ∃ e, RadialData r e

theorem infrared {S : LatticeFamily} (h : s.Realized S)
    (hr : Tendsto s.ratio atTop atTop) (hs : s.Visible) : False := by
  obtain ⟨Q,Δ,M,hu,hβ,hμ,μ,r,e,hd⟩ := h
  obtain ⟨δ,hδ,c,hc,x,y,hxy⟩ := hs
  have hp : ∀ i, 0 < readCharge (M.law i) (dipole (s.seq.a i) (s.seq.b i)) := by
    rw [hμ]
    exact s.bounds.positive
  have hl : Regularity M.u M.β (fun i =>
      response (M.law i) (s.seq.a i) (s.seq.b i) (s.seq.N i)) := by
    rw [hu,hβ,hμ]
    exact s.regularity hr
  have hv := Truncate.IR.vanish M r hd s.seq.norm hp hl hδ
    (x := x) (y := y) (by rw [hu]; exact hxy.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩)
  rw [hμ] at hv
  obtain ⟨b,hb,hb'⟩ := M.level_lower r hd (by decide : 0 < (12:ℕ))
  rw [hβ,hu] at hb'
  obtain ⟨i,hi,hi',h₀⟩ := (hxy.and (hb'.and (hv.eventually_lt_const
    (by positivity : (0:ℝ) < c*b^2)))).exists
  apply h₀.not_ge
  have ht := pow_le_pow_left₀ hb.le hi' 2
  rw [mul_pow] at ht
  exact (mul_le_mul_of_nonneg_left ht hc.le).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hi.2.2.2 (sq_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Run
end
