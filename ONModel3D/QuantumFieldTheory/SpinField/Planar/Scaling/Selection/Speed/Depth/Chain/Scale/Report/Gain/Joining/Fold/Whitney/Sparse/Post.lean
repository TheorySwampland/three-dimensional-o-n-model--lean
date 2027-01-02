module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Signed

/-! Using one common postprocessing never increases the distance between the signed observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg average)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Toll (evaluate)
open Magnetic.Word.Observation (scalar record Charge Budget)
open Meet.Reading (project)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s s' k : ℕ} {x x' : X}
    {M ε η α δ H : ℝ} {d N : ℕ}

theorem process [Nonempty A] (hc : Consistent U) (h : Post G F) :
    distance U s s' i x x' k F ≤ distance U s s' i x x' k G := by
  obtain ⟨L,hL⟩ := Toll.post hc h
  have he (n : ℕ) (y : X) (a : I) :
      signed U n i y k F a = ∑ b, L.mass b a * signed U n i y k G b := by
    simp only [signed,WordJet.read,hL,map_sum,coeff_C_mul,mul_sum]
    rw [sum_comm]
  simp only [distance,gap,he,← sum_sub_distrib,← mul_sub]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  simp only [abs_mul,abs_of_nonneg (L.nonneg ..),← sum_mul,L.one,one_mul]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
