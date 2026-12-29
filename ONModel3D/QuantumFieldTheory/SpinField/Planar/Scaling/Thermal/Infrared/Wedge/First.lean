module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Pair

/-! Positivity and the single replica insertion identify the first
possible energy of a shrinking vector. The argument concerns this one
vector and does not require a cone of all band projections. -/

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

open Dose.Neutral.Fourier (Label cosine charge middle shrink flow_cosine two)
open Dose.Neutral.Dipole (base shift plain)

variable {K : Kernel 2} {Δ d e : ℝ} {x : Magnetic K Δ}
  {q : Fin 2 → Bool} {z : Config 2 2}

theorem hidden_pair (h : Dose.Leg.Geometry K Δ) (hf : Channel.Floor K Δ e)
    (hd : d < e) (hx : Eigen (magneticExtension K) Δ d x)
    (hc : ⟪x,Dose.Neutral.Dipole.vacuum K Δ⟫_ℝ = 0)
    (hz : Good z) (hq : charge q = 0) : ⟪x,cosine K Δ z q⟫_ℝ = 0 := by
  obtain ⟨v,w,hv,rfl⟩ := middle hz
  obtain ⟨s,hs,hv',hw'⟩ := Dose.Neutral.Fourier.shrink v w
  let a := s • v
  let b := s • w
  have he : s • (![v+w,-v+w] : Config 2 2) = shift ![a,-a] b := by
    funext j
    fin_cases j <;> simp [shift,smul_add,a,b]
  have hg := hz.shrink hs.1 hs.2
  rw [he] at hg
  have ha : a ≠ 0 := smul_ne_zero hs.1.ne' hv
  have hm := hf.translate h (hd.trans (lt_add_one _)) ha hv' hw' hg hx.band
  rw [hf.zero h hd ha (hv'.trans (by norm_num)) hx.band hc] at hm
  have ht := flow_symm h.conformal h.bounded hs x (cosine K Δ ![v+w,-v+w] q)
  rw [hx _ hs,real_inner_smul_left,flow_cosine h hs hz,real_inner_smul_right,he,
    two hq (shift ![a,-a] b),Fin.sum_univ_two] at ht
  rw [plain] at hm
  rw [hm,mul_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Real.rpow_pos_of_pos hs.1 _).ne'

theorem Positive.lower (h : Positive x) (hg : Dose.Leg.Geometry K Δ)
    (hf : Channel.Floor K Δ e) (hx : Eigen (magneticExtension K) Δ d x)
    (hs : x ∈ Insert.neutral K Δ) (hc : ⟪x,Dose.Neutral.Dipole.vacuum K Δ⟫_ℝ = 0)
    (hn : x ≠ 0) : e ≤ d :=
  le_of_not_gt fun hd => hn (h.vanish hg hs hc fun a =>
    hidden_pair hg hf hd hx hc a.good a.neutral)

theorem Positive.visible (h : Positive x) (hg : Dose.Leg.Geometry K Δ)
    (hv : Infrared.Pair.UnitVacuum K Δ) (hW : Spin.Sector (Infrared.Pair.centered K Δ))
    (hf : Channel.Floor K Δ e) (he : 1 ≤ e) (hd : d < e+1) (hd' : d < 3)
    (hx : Eigen (magneticExtension K) Δ d x)
    (hs : x ∈ Insert.neutral K Δ) (hc : ⟪x,Dose.Neutral.Dipole.vacuum K Δ⟫_ℝ = 0)
    (hn : x ≠ 0) : ⟪x,base K Δ⟫_ℝ ≠ 0 := by
  intro hz
  have hd₀ := he.trans (h.lower hg hf hx hs hc hn)
  apply hn
  refine h.vanish hg hs hc fun a => ?_
  exact (Pair.response hg hv hW hf hd₀ hd hd' hx hc a.good a.neutral).trans (by rw [hz,mul_zero])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
