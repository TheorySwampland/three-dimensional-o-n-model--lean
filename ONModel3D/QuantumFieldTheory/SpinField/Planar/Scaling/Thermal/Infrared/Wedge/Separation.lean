module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Tangent

/-! A single pair of signed insertions separates a positive neutral
state from a dipole state of any other energy. Neither the charged
leg nor the vacuum column is changed between the two signs. -/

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

open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)
open Stress.Fusion.Odd
open Dose.Neutral.Dipole (base)
open Dose.Leg.Insert (site site_ne site_inside)

variable {K : Kernel 2} {Δ d e : ℝ} {x y : Magnetic K Δ}

def Inserts (d e : ℝ) (x y : Magnetic K Δ) : Prop :=
  ∃ i : Fin 3, ∀ᶠ k in atTop, ∀ b,
    Tangent ⟪x,y⟫_ℝ (wedge (matrix i (legs i d e x y) k b) false true)

theorem orthogonal (h : Dose.Leg.Geometry K Δ)
    (hx : Eigen (magneticExtension K) Δ d x) (hy : Eigen (magneticExtension K) Δ e y)
    (hne : d ≠ e) : ⟪x,y⟫_ℝ = 0 := by
  have ht : UnitRadius (1/2) := ⟨by norm_num,by norm_num⟩
  have hh := flow_symm h.conformal h.bounded ht x y
  rw [hx _ ht,hy _ ht,real_inner_smul_left,real_inner_smul_right] at hh
  by_contra hn
  exact hne ((Real.rpow_right_inj ht.1 (by norm_num)).mp (mul_right_cancel₀ hn hh))

variable {Q : FieldLaw 2} {μ : Spectrum} (r : Bond.Radial Q Δ μ)
    (h : Dose.Leg.Geometry r.K Δ) (hw : WordBound Q)
    {u v : Magnetic r.K Δ}

include h hw in
theorem same (hs : realSpan r.K Δ ≤ sector Δ (Magnet.state r.K Δ 0))
    (hf : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ (Δ+1)))
    (hd : 0 < d) (he : 0 < e)
    (hu : u ∈ Insert.neutral r.K Δ) (hv : v ∈ Insert.neutral r.K Δ)
    (hud : Eigen (magneticExtension r.K) Δ d u)
    (hve : Eigen (magneticExtension r.K) Δ e v)
    (hu' : DipoleLaw r.K Δ d u) (hv' : DipoleLaw r.K Δ e v)
    (h₁ : ⟪u,base r.K Δ⟫_ℝ ≠ 0) (h₂ : ⟪v,base r.K Δ⟫_ℝ ≠ 0)
    (ht : Inserts d e u v) : d = e := by
  by_contra hne
  obtain ⟨i,hi⟩ := ht
  let Y := legs i d e u v
  have hr : ∀ j, Y j ∈ realSpan r.K Δ := by
    rintro (_ | b)
    · exact pole_real (site_ne _) (site_inside _)
    cases b
    · exact Insert.real r h hw _ d hu
    exact Insert.real r h hw _ e hv
  have hz : ∀ j, Balanced (Dose.Leg.pair i).2 (Y j) := by
    rintro (_ | b)
    · exact Insert.balanced_site h (pair_lt i).ne
    cases b
    · exact transverse r h hw hu' (pair_lt i).ne
    exact transverse r h hw hv' (pair_lt i).ne
  apply mul_ne_zero h₁ h₂
  refine separate (Y := Y) (v := false) (w := true) h (by linarith only [r.lower])
    (by linarith only [r.upper]) hs hf rfl hr hz (responds r h hw hu' i)
    (responds r h hw hv' i) hd he ?_
  filter_upwards [hi] with k hk b
  exact (hk b).zero (orthogonal h hud hve hne)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
