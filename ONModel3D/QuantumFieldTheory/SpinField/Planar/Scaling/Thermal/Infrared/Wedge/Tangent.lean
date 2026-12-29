module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Detection
import MaximalCorrelation.Covariance

/-! Only one signed insertion at a time is needed for a positive
shrinking state. A test may first be smeared, with its own bound for
the quadratic term. At zero constant term every resulting linear
reading vanishes, including the subsequent point limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Dose.Leg
open Dose.Neutral (MatrixElement wedge)
open Dose.Leg.Insert (evenForm oddForm buffer)
open Dose.Neutral.Angular (step)
open scoped Topology InnerProductSpace

open Dose.Neutral.Fourier (Label Cut cut mean_pos)
open Dose.Neutral.Dipole (vacuum)

def Tangent (u v : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ a b : ℝ, |a-v| < ε ∧ ∀ t : ℝ, 0 ≤ u + 2*a*t + b*t^2

variable {u v : ℝ}

theorem Tangent.zero (h : Tangent u v) (hu : u = 0) : v = 0 := by
  by_contra hv
  obtain ⟨a,b,ha,hb⟩ := h _ (abs_pos.mpr hv)
  have hh : a^2 ≤ b*u := by
    apply QFTInfra.LatticeMaximalCorrelation.sq_le_of_quadratic
    intro t
    linarith only [hb t]
  rw [hu,mul_zero] at hh
  have hz := sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  rw [hz,zero_sub,abs_neg] at ha
  exact (lt_irrefl _ ha)

theorem Tangent.of_limits
    (h : ∀ ε > (0:ℝ), ∃ (a B : ℝ) (x y : ℕ → ℝ),
      |a-v| < ε ∧ Tendsto x atTop (𝓝 u) ∧ Tendsto y atTop (𝓝 a) ∧
      ∀ t : ℝ, ∀ᶠ i in atTop, 0 ≤ x i + 2*y i*t + B*t^2) : Tangent u v := by
  intro ε hε
  obtain ⟨a,B,x,y,ha,hx,hy,hB⟩ := h ε hε
  exact ⟨a,B,ha,fun t =>
    ge_of_tendsto ((hx.add ((hy.const_mul 2).mul_const t)).add_const _) (hB t)⟩

variable {K : Kernel 2} {Δ : ℝ} {x : Magnetic K Δ} {k : ℕ}

/-- Positive neutral words and a single replica insertion with each
word split into a dipole and its complement. -/
structure Positive (x : Magnetic K Δ) : Prop where
  word : ∀ n (b : Label n), 0 ≤ ⟪x,b.read K Δ⟫_ℝ
  insert : ∀ n (b : Label (n+1)) (c : Cut b),
    Tangent ⟪x,c.rest.read K Δ⟫_ℝ
      (⟪x,c.mixed K Δ⟫_ℝ * c.pair.mean K Δ -
        ⟪x,c.pair.read K Δ⟫_ℝ * ⟪vacuum K Δ,c.mixed K Δ⟫_ℝ)

theorem Positive.vanish (h : Positive x) (hg : Dose.Leg.Geometry K Δ)
    (hs : x ∈ Insert.neutral K Δ) (hc : ⟪x,vacuum K Δ⟫_ℝ = 0)
    (hz : ∀ b : Label 0, ⟪x,b.read K Δ⟫_ℝ = 0) : x = 0 := by
  refine Dose.Neutral.Fourier.separate hc ?_ hs
  intro n b
  induction n with
  | zero => exact hz b
  | succ n ih =>
    obtain ⟨c⟩ := cut b
    have he := (h.insert n b c).zero (ih c.rest)
    rw [hz c.pair,zero_mul,sub_zero] at he
    have hm := (mul_eq_zero.mp he).resolve_right (mean_pos hg c.pair).ne'
    rw [c.mixed_eq,real_inner_smul_right,inner_add_right] at hm
    exact le_antisymm (by linarith only [hm,h.word _ c.other]) (h.word _ b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
