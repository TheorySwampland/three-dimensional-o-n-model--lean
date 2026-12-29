module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel

/-! Determine the energy of any single positive neutral eigenvector
visible in the low magnetic window by inserting against a known dipole
state. No simplicity of the neutral eigenspace is used. -/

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

open Dose.Neutral.Fourier (sign charge two)
open Dose.Neutral.Dipole (base)
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)
open Stress.Fusion.Odd (Full)

variable {Q : FieldLaw 2} {μ : Spectrum} {Δ d e : ℝ} (r : Bond.Radial Q Δ μ)
    (h : Dose.Leg.Geometry r.K Δ) (ho : OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)))
    (hs : Spin.Sector (Infrared.Pair.centered r.K Δ)) (hf : Channel.Floor r.K Δ e)
    {x y : Magnetic r.K Δ}

include h ho hs hf

theorem pair_law (hd₀ : 1 ≤ d) (hd : d < e+1) (hd' : d < 3)
    (hx : Eigen (magneticExtension r.K) Δ d x) (hn : x ∈ Insert.neutral r.K Δ) :
    DipoleLaw r.K Δ d x := by
  intro v w hv
  have hq : charge ![true,false] = 0 := by simp [charge,sign,Fin.sum_univ_two]
  have hp := Pair.response h (Dose.Neutral.Dipole.vacuum_unit r h) hs hf hd₀ hd hd' hx
    (Dose.Neutral.Dipole.vacuum_orthogonal r h hx (one_pos.trans_le hd₀)) hv hq
  rw [two hq,Fin.sum_univ_two,inner_add_right,← Kernel.two_color r ho h hn hv] at hp
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hp
  linarith only [hp]

theorem energy (hw : WordBound Q) (hu : Full r.K Δ)
    (hb : FiniteDimensional ℝ (Stress.Insertion.Radial.Band (magneticExtension r.K) Δ (Δ+1)))
    (he : 1 ≤ e) (hd : d < e+1) (hd' : d < 3)
    (hx : Eigen (magneticExtension r.K) Δ d x)
    (hn : x ∈ Insert.neutral r.K Δ) (hc : ⟪x,Dose.Neutral.Dipole.vacuum r.K Δ⟫_ℝ = 0)
    (hpos : Positive x) (hne : x ≠ 0)
    (hy : Eigen (magneticExtension r.K) Δ e y)
    (hm : y ∈ Insert.neutral r.K Δ) (hz : ⟪y,base r.K Δ⟫_ℝ ≠ 0)
    (hi : Inserts d e x y) : d = e ∧ ⟪x,base r.K Δ⟫_ℝ ≠ 0 := by
  have hl := hpos.lower h hf hx hn hc hne
  have hv := hpos.visible h (Dose.Neutral.Dipole.vacuum_unit r h) hs hf he hd hd' hx hn hc hne
  exact ⟨same r h hw (Kernel.real_sector r ho h hu) hb (one_pos.trans_le (he.trans hl))
    (one_pos.trans_le he) hn hm hx hy
    (pair_law r h ho hs hf (he.trans hl) hd hd' hx hn)
    (pair_law r h ho hs hf he (lt_add_one _) (hl.trans_lt hd') hy hm) hv hz hi,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
