module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Post

/-! The change of observation layer preserves the target law and costs only the variation of the signed truncation at each degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)

theorem step [MeasurableSingletonClass A] {N : ℕ} (hS : S ⊆ box N)
    (hv : Survey.Advances K (U i) (U (i+1)) s x k N ε)
    (hp : K.push p = q) (F : Kernel (↥S → A) I) :
    tested U s i p x k (advance K F) ≤ tested U s (i+1) q x k F + (k+1:ℝ)*ε := by
  rw [tested_eq,tested_eq,Toll.outcome_advance,hp]
  let D (a : I) (d : ℕ) :=
    coeff d (evaluate U s i x (advance K F) a) - coeff d (evaluate U s (i+1) x F a)
  have hh (d : ℕ) (hd : d ∈ range (k+1)) : ∑ a, |D a d| ≤ ε :=
    Toll.variation (k := d) hS (fun r hr => hv r (hr.trans (mem_range_succ_iff.mp hd))) F
  have he : ∑ a, ∑ d ∈ range (k+1), |D a d| ≤ (k+1:ℝ)*ε := by
    rw [sum_comm]
    simpa only [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ] using sum_le_sum hh
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  refine (abs_sub_le _ (WordJet.read k (evaluate U s (i+1) x F a)) _).trans
    (add_le_add le_rfl ?_)
  rw [abs_sub_comm,WordJet.read,WordJet.read,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
