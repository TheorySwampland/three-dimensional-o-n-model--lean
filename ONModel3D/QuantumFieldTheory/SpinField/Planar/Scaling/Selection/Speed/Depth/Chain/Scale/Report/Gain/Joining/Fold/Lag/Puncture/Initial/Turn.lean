module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average an inner scalar prediction over the finite internal color group. Its free first moment is preserved by each relabeling of the same physical sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Finset MeasureTheory NonGaussian Stress.Fixed TreeJet WordJet PowerSeries
open StatisticalMechanics PhaseDiagram
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant turn color)
open Expense (action)
open scoped Classical

local notation "G" => Recovery.Letter.Restart.Symmetry.Spin

variable {A I : Type} [Fintype A] [Fintype I] {L n k : ℕ} {S : Finset Site}
    {U : Set Site} {p : Site} {P : Sensor A 0 L} {β : Group3 →* Equiv.Perm A}
    {V : Kernel (↥S → A) I} {e : Equiv.Perm I} {a : Group3}
    {Q : Model (↥S → A)} {X : (↥S → A) → Direction}
    {r M η : ℝ} {f : G → I → Direction}

theorem scalar_turn (hp : Covariant β (reader P)) (ha : a.1 = 1)
    (hv : Expense.Commutes V (Expense.flip (β a) ↥S) e)
    (p : Site) (u : I → ℝ) (σ : SpinConfiguration 2) :
    V.shifted P p u (rotateConfig (color a.2) σ) = V.shifted P p (u ∘ e) σ := by
  let τ := StatisticalMechanics.shift (-p) σ
  have h (x : Site) (b : A) :
      (P.read (rotateConfig (color a.2) τ) x).mass (β a b) = (P.read τ x).mass b := by
    have he := hp a τ x b
    rw [turn,ha,inv_one,map_one] at he
    exact he
  have hh (i : I) : V.obs P (e i) (rotateConfig (color a.2) τ) = V.obs P i τ := by
    change (∑ w : ↥S → A, (∏ t, (P.read (rotateConfig (color a.2) τ) t.val).mass (w t)) *
      V.prob w (e i)) = ∑ w : ↥S → A, (∏ t, (P.read τ t.val).mass (w t)) * V.prob w i
    symm
    refine Fintype.sum_equiv (Expense.flip (β a) ↥S) _ _ fun w => ?_
    exact (congrArg₂ (· * ·) (prod_congr rfl fun t _ => h t.val (w t)) (hv w i)).symm
  change V.value P u (rotateConfig (color a.2) τ) = V.value P (u ∘ e) τ
  rw [Kernel.value,Kernel.value]
  symm
  exact Fintype.sum_equiv e _ _ fun i => by rw [hh]; rfl

theorem mass_turn (hp : Covariant β (reader P)) (ha : a.1 = 1)
    (hv : Expense.Commutes V (Expense.flip (β a) ↥S) e)
    (hh : V.Housed P p n) (k : ℕ) (r : ℝ) (u : I → Direction) :
    (V.reference P p n n).mass k r (u ∘ e) = (V.reference P p n n).mass k r u := by
  let g := fun i => testNorm k r (u i)
  change (V.reference P p n n).mean (g ∘ e) = (V.reference P p n n).mean g
  rw [Kernel.reference_mean,Kernel.reference_mean]
  simp_rw [← scalar_turn hp ha hv p g]
  exact integral_freeCube_rotate (V.shifted_bounded P p g).1 (hh g) (color a.2)

def count : ℝ := Fintype.card G

theorem count_pos : 0 < count := Nat.cast_pos.mpr Fintype.card_pos

def mixture (f : G → I → Direction) (i : I) : Direction :=
  C count⁻¹ * ∑ a, f a i

theorem mixture_bound (E : Scalar.Charge I) (h : ∀ a, E.mass k r (f a) ≤ M) :
    E.mass k r (mixture f) ≤ M := by
  have hn := count_pos
  have h₀ (i : I) : testNorm k r (mixture f i) ≤ count⁻¹ * ∑ a, testNorm k r (f a i) := by
    rw [mixture,test_scale,abs_of_pos (inv_pos.mpr hn)]
    exact mul_le_mul_of_nonneg_left (map_sum_le_sum ..) (inv_pos.mpr hn).le
  refine (E.mean_mono h₀).trans ?_
  have he : count⁻¹ * ∑ a, E.mass k r (f a) ≤ M := by
    rw [inv_mul_le_iff₀ hn]
    exact (sum_le_sum (s := univ) fun i _ => h i).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul,count])
  refine le_trans (le_of_eq ?_) he
  simp only [Scalar.Charge.mean,Scalar.Charge.mass,mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm ..

theorem mixture_prediction (h : ∀ a, Prediction Q k r U V X (f a) M η) :
    Prediction Q k r U V X (mixture f) M η := by
  have hn := count_pos
  have h₀ := (Prediction.sum h).scale (C count⁻¹)
  have ht : testNorm k r (C count⁻¹) = count⁻¹ := by
    simp only [testNorm,radius_C,realNorm_eq,abs_of_pos (inv_pos.mpr hn)]
  have he : (fun _ => C count⁻¹) * (∑ _ : G, X) = X := by
    funext x
    rw [Pi.mul_apply,Finset.sum_apply,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
      ← map_natCast (C : ℝ →+* Direction),← map_mul]
    change C (count⁻¹ * count) * X x = X x
    rw [inv_mul_cancel₀ hn.ne',map_one,one_mul]
  rw [he,ht] at h₀
  have h₁ (M : ℝ) : count⁻¹ * ∑ _ : G, M = M := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hn.ne' M
  rw [h₁,h₁] at h₀
  exact h₀

omit [Fintype A] in
theorem mixture_symmetric {T : Finset Site} (β : Group3 →* Equiv.Perm A)
    (u : (↥T → A) → Direction) (a : Group3) (ha : a.1 = 1) (x : ↥T → A) :
    mixture (fun b : G => u ∘ action β T (1,b)) (action β T a x) =
      mixture (fun b : G => u ∘ action β T (1,b)) x := by
  unfold mixture
  refine congrArg (C count⁻¹ * ·) (Fintype.sum_equiv (Equiv.mulRight a.2) _ _ fun b => ?_)
  apply congrArg u
  funext t
  have he : (1,b) * a = ((1:Recovery.Letter.Restart.Symmetry.Space),b*a.2) := by
    ext <;> simp [ha]
  change β (1,b) (β a (x t)) = β (1,b*a.2) (x t)
  rw [← Equiv.Perm.mul_apply,← map_mul,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
