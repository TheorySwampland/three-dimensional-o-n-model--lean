module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the uniform error for raw template products through the two endpoint sums and attach the full radial volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction

open Network Finset PowerSeries WordJet
open Network.Flow (Ends Frame)
open Meet.Graph (Entries)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {k n : ℕ} {δ H : ℝ}

def weight (E : Ends κ) (i j : κ) (q : Fin E.count × Fin E.count) :=
  E.left i q.1 * E.right j q.2

def total (E : Ends κ) : ℝ :=
  ∑ i, ∑ j, ∑ q, |weight E i j q|

theorem total_nonneg (E : Ends κ) : 0 ≤ total E := by unfold total; positivity

theorem total_le (E : Ends κ) (i j : κ) :
    (∑ q, |weight E i j q|) ≤ total E := by
  exact (single_le_sum (f := fun c => ∑ q, |weight E i c q|) (fun _ _ => by positivity)
    (mem_univ j)).trans (single_le_sum (f := fun a => ∑ c, ∑ q, |weight E a c q|)
      (fun _ _ => by positivity) (mem_univ i))

def weighted (E : Ends κ) (Y : Fin E.count → Fin E.count → Direction) : Matrix κ κ Direction :=
  Matrix.of fun i j => ∑ q, weight E i j q • Y q.1 q.2

theorem scaled {Y : Fin F.ends.count → Fin F.ends.count → Direction}
    {Z : Flow.Family → Direction} (hδ : 0 ≤ δ) (hH : (F.ratio.val^3)^n ≤ H)
    (h : ∀ a c, ∀ q ≤ k, |coeff q (Y a c) - coeff q (Z (F.bridge a c n))| ≤ δ) :
    Entries (testNorm k 1) ((F.ratio.val^3)^n • weighted F.ends Y - Projection.scaled F Z n)
      (H * (total F.ends * (((k:ℝ)+1)*δ))) := by
  intro i j
  let v := (F.ratio.val^3)^n
  have hv : 0 ≤ v := pow_nonneg (pow_nonneg F.ratio.property.le 3) n
  have hb : ∀ a c, testNorm k 1 (Y a c - Z (F.bridge a c n)) ≤ ((k:ℝ)+1)*δ := by
    intro a c
    simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one,map_sub]
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] using
      sum_le_sum (s := range (k+1)) (fun q hq => h a c q (mem_range_succ_iff.mp hq))
  rw [Projection.scaled,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,← smul_sub,
    PowerSeries.smul_eq_C_mul,test_scale,abs_of_nonneg hv]
  refine mul_le_mul hH ?_ (apply_nonneg _ _) (hv.trans hH)
  change testNorm k 1 ((∑ q, weight F.ends i j q • Y q.1 q.2) -
      ∑ q, weight F.ends i j q • Z (F.bridge q.1 q.2 n)) ≤ _
  rw [← sum_sub_distrib]
  refine (map_sum_le_sum _ _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (total_le F.ends i j) (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun q _ => ?_
  rw [← smul_sub,PowerSeries.smul_eq_C_mul,test_scale]
  exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction
end
