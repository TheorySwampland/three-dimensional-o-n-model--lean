module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground

/-! A one-dimensional centered front is spanned by the nonzero ground reading. -/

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

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Thermal.Infrared
open Stress.Fusion.Odd
open Stress.Insertion

namespace Level


theorem line (p : Profile K Δ) {e : ℝ} (he : 0 < e) (hf : Channel.Floor K Δ e)
    (hn : Channel.ground p.geometry e ≠ 0) (hr : Module.finrank ℝ (front K Δ e) ≤ 1)
    (hb : FiniteDimensional ℝ (Band (magneticExtension K) Δ e))
    {x : Magnetic K Δ} (hx : x ∈ front K Δ e) :
    x ∈ ℝ ∙ Channel.ground p.geometry e := by
  let y := Channel.ground p.geometry e
  have hy := Channel.ground_eigen p.geometry he hf
  have ho : ⟪y,vacuum K Δ⟫_ℝ = 0 := by
    have ht : UnitRadius (1/2) := ⟨by norm_num,by norm_num⟩
    have hi := flow_symm p.geometry.conformal p.geometry.bounded ht y (vacuum K Δ)
    rw [hy _ ht,real_inner_smul_left,flow_vacuum p.geometry ht] at hi
    by_contra h
    exact (Real.rpow_lt_one ht.1.le (by norm_num) he).ne
      (mul_right_cancel₀ h (hi.trans (one_mul _).symm))
  have hm : y ∈ front K Δ e :=
    ⟨centered_iff.mpr ⟨Wedge.Ground.neutral p.geometry e,ho⟩,hy.band⟩
  let _ : FiniteDimensional ℝ (front K Δ e) :=
    Submodule.finiteDimensional_of_le (show front K Δ e ≤ Band (magneticExtension K) Δ e
      from inf_le_right)
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hr
  obtain ⟨a,ha⟩ := hv ⟨x,hx⟩
  obtain ⟨b,hb⟩ := hv ⟨y,hm⟩
  have h₁ : a • v.val = x := congrArg Subtype.val ha
  have h₂ : b • v.val = y := congrArg Subtype.val hb
  have h₀ : b ≠ 0 := by
    intro hz
    exact hn (h₂.symm.trans (by rw [hz,zero_smul]))
  rw [Submodule.mem_span_singleton]
  change ∃ c : ℝ, c • y = x
  exact ⟨a/b,by rw [← h₂,smul_smul,div_mul_cancel₀ _ h₀,h₁]⟩

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
