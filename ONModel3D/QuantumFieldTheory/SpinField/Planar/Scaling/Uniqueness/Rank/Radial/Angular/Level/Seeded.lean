module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Cone

/-! Evaluate the generators against a dual vacuum wedge. The first
coefficient is read in the limit, while a fixed approximant provides
the quadratic term in the positivity test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ : ℝ}

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Thermal.Infrared
open Stress.Fusion.Odd
open Stress.Insertion

namespace Level

variable {x : Magnetic K Δ}

open Thermal.Dose.Neutral (Dual)
open Thermal.Dose.Neutral.Fourier (Label Cut)
open Double (wedge wedge_inner)
variable {C : ProperCone ℝ (Copies K Δ)}


theorem Seeded.positive (h : Seeded C) (hv : ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1)
    (hc : ⟪x,vacuum K Δ⟫_ℝ = 0) (hx : Dual C (wedge (vacuum K Δ) x)) :
    Wedge.Positive x := by
  have read (y : Magnetic K Δ) :
      ⟪wedge (vacuum K Δ) x,wedge (vacuum K Δ) y⟫_ℝ = ⟪x,y⟫_ℝ := by
    rw [wedge_inner,hv,hc,mul_zero,sub_zero,one_mul]
  constructor
  · intro n b
    let a : Sheet := ⟨_,b.q,b.p,b.good⟩
    have hm : 0 < a.mass Δ := Finset.prod_pos fun i _ => mass_pos _ (a.good.2.1 i)
    have hh := hx _ (h.word a b.neutral)
    rw [read,Sheet.value_eq,real_inner_smul_right] at hh
    exact nonneg_of_mul_nonneg_right hh hm
  · intro n b c ε hε
    obtain ⟨A,B,hA,hB⟩ := h.cut n b c
    have ht := (tendsto_const_nhds (x := wedge (vacuum K Δ) x)).inner (𝕜 := ℝ) hA
    rw [wedge_inner,mul_comm _ ⟪x,c.mixed K Δ⟫_ℝ,
      mul_comm _ ⟪x,c.pair.read K Δ⟫_ℝ] at ht
    obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
    rw [Real.dist_eq] at hj
    refine ⟨_,⟪wedge (vacuum K Δ) x,B j⟫_ℝ,hj,fun t => ?_⟩
    have hn := hx _ (hB j t)
    rw [inner_add_right,inner_add_right,read,real_inner_smul_right,real_inner_smul_right] at hn
    rwa [mul_right_comm (2 : ℝ) t,mul_comm (t^2)] at hn

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
