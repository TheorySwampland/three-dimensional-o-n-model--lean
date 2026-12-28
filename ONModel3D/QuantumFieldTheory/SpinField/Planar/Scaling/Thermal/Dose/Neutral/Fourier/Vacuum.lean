module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Projection

/-! Use a dipole as the inserted word. Its vacuum coefficient
is strictly positive by the two-point law, for every placement
of the other legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Leg (Magnetic Geometry)
open Uniqueness.Rank.Radial hiding step
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {m k : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : FieldLaw 2} {μ : Spectrum}

def Label.mean (a : Label k) (K : Kernel 2) (Δ : ℝ) :=
  ⟪Dipole.vacuum K Δ,a.read K Δ⟫_ℝ

theorem vacuum_two (h : Geometry K Δ) {p : Config 2 2} (hp : Good p) (i : Fin 2) :
    ⟪Dipole.vacuum K Δ,state (magneticExtension K) Δ ![i,i] p⟫_ℝ =
      radius (p 0 - p 1) ^ (-2 * Δ) := by
  let b := hp.word ![i,i]
  have hc := Dipole.raw_inner h Dipole.emptyWord b
  have hl : Fin.append Dipole.emptyWord.label b.label = ![i,i] := by
    funext j
    fin_cases j <;> rfl
  have hx : Fin.append Dipole.emptyWord.outer b.point = ![p 0,p 1] := by
    funext j
    fin_cases j <;> rfl
  rw [Dipole.vacuum_weight,inv_one,one_mul,vector_eq_state _ _ b] at hc
  erw [hl,hx,h.pair i i _ _ (hp.1.ne (by decide)),ite_eq_left rfl,interaction_radius] at hc
  exact hc

theorem mean_two (h : Geometry K Δ) (a : Label 0) :
    a.mean K Δ = 2 * radius (a.p 0 - a.p 1) ^ (-2 * Δ) := by
  change ⟪Dipole.vacuum K Δ,cosine K Δ (m := 2) a.p a.q⟫_ℝ = _
  rw [two a.neutral,Fin.sum_univ_two,inner_add_right,
    vacuum_two h a.good,vacuum_two h a.good,two_mul]

theorem mean_pos (h : Geometry K Δ) (a : Label 0) : 0 < a.mean K Δ := by
  rw [mean_two h]
  exact mul_pos zero_lt_two (Real.rpow_pos_of_pos (radius_pos (sub_ne_zero.mpr
    (a.good.1.ne (by decide)))) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier
end
