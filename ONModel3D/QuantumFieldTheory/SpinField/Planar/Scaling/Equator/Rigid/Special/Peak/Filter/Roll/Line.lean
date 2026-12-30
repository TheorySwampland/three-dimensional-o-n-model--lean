module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform line average commutes with every lattice gradient. Along
its own direction the difference telescopes to four endpoint readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Roll

open Filter Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Displacement (step step_mem add_mem negative_mem InBox)
open QFTInfra.LatticeMaximalCorrelation (shift incr shift_zero shift_smul shift_sub shift_shift shift_comm)
open scoped Topology

variable {ν : Grid.Law} {s U : ℝ} {X Y : Observable} {r m n l : ℕ} {k i : Fin 3}

def line (k : Fin 3) (m : ℕ) (X : Observable) : Observable :=
  Displacement.average (Finset.range m) (fun r => r • step k) X

theorem line_eq (k : Fin 3) (m : ℕ) (X : Observable) :
    line k m X = (m:ℝ)⁻¹ • ∑ r ∈ Finset.range m, shift (r • step k) X := by
  rw [line,Displacement.average,Finset.card_range]

theorem bounded (hX : IsBoundedObservable X) (k : Fin 3) (m : ℕ) :
    IsBoundedObservable (line k m X) := by
  rw [line_eq]
  exact (.finsetSum _ (fun _ => hX.translate _) _ : IsBoundedObservable _).smul _

theorem segment (k : Fin 3) {r m : ℕ} (hr : r ≤ m) : r • step k ∈ box m := by
  apply Cut.box_subset hr
  clear hr
  induction r with
  | zero => rw [zero_smul]; exact Displacement.origin_mem _
  | succ r ih =>
    rw [succ_nsmul]
    exact add_mem ih (step_mem k)

theorem inside (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X) (k : Fin 3) (m : ℕ) :
    InBox ν (r+m) (line k m X) :=
  Displacement.average_support hν hX fun _ h => segment k (Finset.mem_range.mp h).le

theorem shifted (z : Site) (k : Fin 3) (m : ℕ) (X : Observable) :
    shift z (line k m X) = line k m (shift z X) := by
  have he (f : ℕ → Observable) :
      shift z (∑ r ∈ Finset.range m, f r) = ∑ r ∈ Finset.range m, shift z (f r) := by
    funext σ
    simp only [shift,Function.comp_apply,Finset.sum_apply]
  simp only [line_eq,shift_smul,he,shift_comm z]

theorem shift_grad (z : Site) (s : ℝ) (X : Observable) (i : Fin 3) :
    shift z (grad s X i) = grad s (shift z X) i := by
  rw [grad_apply,grad_apply,shift_smul,shift_sub,shift_comm z,shift_comm z]

theorem commute (s : ℝ) (k : Fin 3) (m : ℕ) (X : Observable) (i : Fin 3) :
    grad s (line k m X) i = line k m (grad s X i) := by
  rw [grad_apply,grad_apply,shifted,shifted]
  simp only [line_eq,shift_smul,shift_sub,Finset.sum_sub_distrib,← Finset.smul_sum]
  rw [smul_comm,← smul_sub]

theorem forward (k : Fin 3) (m : ℕ) (X : Observable) :
    incr (step k) (line k m X) = (m:ℝ)⁻¹ • (shift (m • step k) X - X) := by
  let f (r : ℕ) := shift (r • step k) X
  have hs (r : ℕ) : shift (r • step k) (shift (step k) X) = f (r+1) := by
    unfold f
    rw [shift_shift,succ_nsmul]
  rw [incr,shifted,line_eq,line_eq,← smul_sub,← Finset.sum_sub_distrib]
  simp only [hs]
  rw [Finset.sum_range_sub f]
  simp only [f,zero_smul,shift_zero]

theorem slope (s : ℝ) (k : Fin 3) (m : ℕ) (X : Observable) :
    grad s (line k m X) k = (s/2 * (m:ℝ)⁻¹) •
      ((shift (m • step k) X - X) +
        (shift (-step k) (shift (m • step k) X) - shift (-step k) X)) := by
  rw [grad,Displacement.central_eq,forward,shift_smul,shift_sub,← smul_add,smul_smul,
    smul_smul,div_eq_mul_inv]

def Stable (r n : ℕ) (U : ℝ) (X : Observable) : Prop :=
  ∀ z ∈ box r, prediction (shift z X) n ≤ U

theorem Stable.price (h : Stable r n U X) : prediction X n ≤ U := by
  simpa only [shift_zero] using h 0 (Displacement.origin_mem _)

theorem Stable.line (h : Stable r n U X) (hX : IsBoundedObservable X) (k : Fin 3)
    (hm : 0 < m) (hl : l+m ≤ r) : Stable l n U (Roll.line k m X) := by
  intro z hz
  rw [shifted,line_eq,prediction_smul,abs_of_pos (by positivity : 0 < (m:ℝ)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < (m:ℝ))]
  refine (Gap.Screen.Flow.prediction_sum
    (F := fun a => shift (a • step k) (shift z X)) (fun _ _ => (hX.translate _).translate _) _).trans ?_
  rw [show (m:ℝ)*U = ∑ _a ∈ Finset.range m, U by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [shift_comm,shift_shift]
  exact h _ (Cut.box_subset hl (add_mem hz (segment k (Finset.mem_range.mp ha).le)))

theorem price_sub (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (n : ℕ) :
    prediction (X-Y) n ≤ prediction X n + prediction Y n := by
  have ht := prediction_add_le hX (hY.smul (-1)) n
  rw [prediction_smul,abs_neg,abs_one,one_mul,neg_one_smul,← sub_eq_add_neg] at ht
  exact ht

theorem Stable.slope (h : Stable r n U X) (hX : IsBoundedObservable X) (k : Fin 3)
    (hs : 0 ≤ s) (hl : l+m+1 ≤ r) :
    Stable l n (2*(s/m)*U) (grad s (Roll.line k m X) k) := by
  intro z hz
  rw [shift_grad,shifted,Roll.slope,prediction_smul,abs_of_nonneg (by positivity)]
  have hb (w : Site) : IsBoundedObservable (shift w X) := hX.translate _
  have hf (w : Site) (hw : w ∈ box (l+m)) :
      prediction (shift w X) n ≤ U ∧ prediction (shift (-step k) (shift w X)) n ≤ U := by
    rw [shift_shift,add_comm (-step k)]
    have he : w + -step k ∈ box (l+m+1) := Displacement.add_mem hw (negative_mem k)
    exact ⟨h w (Cut.box_subset (by omega : l+m ≤ r) hw),h (w + -step k) (Cut.box_subset hl he)⟩
  have h₁ := hf z (Cut.box_subset (by omega : l ≤ l+m) hz)
  have h₂ := hf (z + m • step k) (Displacement.add_mem hz (segment k (le_refl m)))
  rw [show shift (m • step k) (shift z X) = shift (z + m • step k) X by
    rw [shift_comm,shift_shift]]
  have hc (w : Site) : IsBoundedObservable (shift (-step k) (shift w X)) := (hb w).translate _
  have hsub := price_sub (hb (z + m • step k)) (hb z) n
  have hsub' := price_sub (hc (z + m • step k)) (hc z) n
  have htot := (prediction_add_le ((hb (z + m • step k)).sub (hb z))
    ((hc (z + m • step k)).sub (hc z)) n).trans
    (add_le_add (hsub.trans (add_le_add h₂.1 h₁.1)) (hsub'.trans (add_le_add h₂.2 h₁.2)))
  refine (mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ s/2 * (m:ℝ)⁻¹)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Roll
end
