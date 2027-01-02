module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Signed

/-! A step costs the sum of the two errors of propagation. Neither error depends on the terminal alphabet size. -/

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

theorem hop (hS : S ⊆ box N)
    (hv : Survey.Advances K (U i) (U (i+1)) s x k N η)
    (F : Kernel (↥S → A) I) :
    gap (signed U s i x k (advance K F)) (signed U s (i+1) x k F) ≤ (k+1:ℝ)*η := by
  let W (a : I) (r : ℕ) :=
    coeff r (evaluate U s i x (advance K F) a) - coeff r (evaluate U s (i+1) x F a)
  have hh (d : ℕ) (hd : d ∈ range (k+1)) : ∑ a, |W a d| ≤ η :=
    Toll.variation (k := d) hS (fun r hr => hv r (hr.trans (mem_range_succ_iff.mp hd))) F
  have he : ∑ a, ∑ d ∈ range (k+1), |W a d| ≤ (k+1:ℝ)*η := by
    rw [sum_comm]
    simpa only [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ] using sum_le_sum hh
  refine le_trans ?_ he
  simp only [gap,signed,WordJet.read,← sum_sub_distrib]
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs ..

theorem both (hS : S ⊆ box N)
    (hv : Survey.Advances K (U i) (U (i+1)) s x k N η)
    (hv' : Survey.Advances K (U i) (U (i+1)) s' x' k N η)
    (F : Kernel (↥S → A) I) :
    distance U s s' i x x' k (advance K F) ≤
      distance U s s' (i+1) x x' k F + 2*((k+1:ℝ)*η) := by
  refine (triangle _ (signed U s (i+1) x k F) _).trans ?_
  refine (add_le_add (hop hS hv F) (triangle _ (signed U s' (i+1) x' k F) _)).trans ?_
  rw [symmetric (signed U s' (i+1) x' k F),distance]
  linarith only [hop hS hv' F]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
