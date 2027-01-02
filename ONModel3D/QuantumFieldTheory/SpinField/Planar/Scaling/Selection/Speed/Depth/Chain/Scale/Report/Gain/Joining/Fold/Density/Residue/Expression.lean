module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Linear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Expand the response into the joint reading and the three single-leg tests. The inverse marginal mass is inside a conditional kernel, so it never enters an absolute price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Finset Filter Real WordJet PowerSeries Reference
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open UniqueCFT.Report (Law)
open Profile (Panel base unitSeries)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X]
    (T : Panel A) (q : Law (↥T.sites → A))
    (g : T.Test → X → Direction) (x : X) (h : T.Test →ₗ[ℝ] Direction)
    {Z B M H D E η : ℝ} {k r j d : ℕ}
local notation "w₀" => fun o => T.joint o
local notation "ρ" => fun o => unitSeries (g (T.joint o)) x
local notation "A₀" => fun o i => unitSeries (g (T.marginal o i)) x
local notation "B₀" => fun i => unitSeries (g (T.pair i)) x
local notation "F" => fun o i => T.leg g o i x


def fixed (o : T.Ω) (_ : ↥T.sites → A) := mass T q o
def pairTest (i : T.I) (o : T.Ω) : T.Test := mass T q o • T.pair i

def rest (i : T.I) (o : T.Ω) := ∏ l ∈ T.legs.erase i, T.leg g o l x
def full (o : T.Ω) := ∏ i ∈ T.legs, T.leg g o i x

def point (i : T.I) (o : T.Ω) :=
  (ρ o * ((A₀ o i * referenceRoot (B₀ i))⁻¹ * C (√(q.mean (T.pair i)))⁻¹)) * rest T g x i o

def edge (i : T.I) (o : T.Ω) :=
  ρ o * (F o i * (A₀ o i)⁻¹) * rest T g x i o

def pair (i : T.I) (o : T.Ω) :=
  ρ o * (F o i * (C (1/2:ℝ) * ((B₀ i)⁻¹ * C (q.mean (T.pair i))⁻¹))) * rest T g x i o

def term (h : T.Test →ₗ[ℝ] Direction) (v : T.Ω → Direction) (a : T.Ω → T.Test) :=
  ∑ o ∈ T.atoms, v o * h (a o)

variable (he : base ∘ g = q.mean) (hp : T.Positive q.mean)
include he hp

theorem weighted (o : T.Ω) (ho : o ∈ T.atoms) :
    g (T.joint o) x = C (mass T q o) * ρ o := by
  have hh : base (g (T.joint o)) = q.mean (T.joint o) := congrFun he _
  change g (T.joint o) x = C (mass T q o) * unitSeries (g (T.joint o)) x
  rw [unitSeries,hh,ite_eq_right (hp.joint o ho).ne',mass,
    ← mul_assoc,← map_mul,mul_inv_cancel₀ (hp.joint o ho).ne',map_one,one_mul]

set_option maxHeartbeats 1500000 in
theorem individual (o : T.Ω) (ho : o ∈ T.atoms) (i : T.I) :
    g (T.joint o) x * (Density.leg T g x h o i * rest T g x i o) =
      point T q g x i o * h (marked T q i o) -
      (edge T g x i o * h (marginal T q i o) + pair T q g x i o * h (pairTest T q i o)) := by
  have h₁ : base (g (T.marginal o i)) = q.mean (T.marginal o i) := congrFun he _
  have h₂ : base (g (T.pair i)) = q.mean (T.pair i) := congrFun he _
  rw [weighted T q g x he hp o ho]
  simp only [Density.leg,Density.logChange,Profile.Panel.scale,h₁,h₂,point,edge,pair,marked,marginal,
    pairTest,map_smul,PowerSeries.smul_eq_C_mul,factor,div_eq_mul_inv,mul_inv_rev,map_mul]
  ring

theorem expand :
    pulse T g x h = term T h (full T g x) T.joint +
      ∑ i ∈ T.legs, (term T h (point T q g x i) (marked T q i) -
        (term T h (edge T g x i) (marginal T q i) + term T h (pair T q g x i) (pairTest T q i))) := by
  simp only [pulse,term,← sum_add_distrib,← sum_sub_distrib]
  rw [sum_comm (s := T.legs),← sum_add_distrib]
  refine sum_congr rfl fun o ho => congrArg₂ (· + ·) (mul_comm ..) ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => individual T q g x h he hp o ho i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
