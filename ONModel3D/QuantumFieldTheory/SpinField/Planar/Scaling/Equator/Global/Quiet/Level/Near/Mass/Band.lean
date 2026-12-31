module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mass.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Collar.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise error on the reflected side. The linear face change
multiplies a first-order field change. The zeroth-order face
multiplies the symmetric response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mass

open Critical Critical.Interaction Filter Real Set MeasureTheory
open Split (inside face flux)
open QFTInfra.Foundation (Point)
open Seam (Uniform Modulus)
open Mean (profile)
open scoped Topology

variable {a b d K T s ε κ c r t B E E₁ E₂ p : ℝ} {f : ℝ → ℝ} {x y : Point 2}

open Collar (shape Control)

def bandCost (K s E₁ E₂ p : ℝ) :=
  3*K*s*|E₂| + 2*(9*K*s^2*|E₁|) + 54*K*s^3*p

theorem band_nonneg (hK : 0 < K) (hs : 0 < s) (hp : 0 ≤ p) (E₁ E₂ : ℝ) :
    0 ≤ bandCost K s E₁ E₂ p := by unfold bandCost; positivity

theorem combine {F G H P Q R : ℝ} (hK : 0 < K) (hs : 0 < s)
    (h₀ : |H| ≤ 3*K*s) (h₁ : |F-H| ≤ 9*K*s^2) (h₂ : |G-H| ≤ 9*K*s^2)
    (h₃ : |F+G-2*H| ≤ 54*K*s^3)
    (hP : |P-R| ≤ E₁) (hQ : |Q-R| ≤ E₁) (hR : |P+Q-2*R| ≤ E₂) (hp : |R| ≤ p) :
    |F*P+G*Q-2*(H*R)| ≤ bandCost K s E₁ E₂ p := by
  have ha : |H*(P+Q-2*R)| ≤ 3*K*s*|E₂| := by
    rw [abs_mul]
    exact mul_le_mul h₀ (hR.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
  have hb : |(F-H)*(P-R)| ≤ 9*K*s^2*|E₁| := by
    rw [abs_mul]
    exact mul_le_mul h₁ (hP.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
  have hc : |(G-H)*(Q-R)| ≤ 9*K*s^2*|E₁| := by
    rw [abs_mul]
    exact mul_le_mul h₂ (hQ.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
  have hd : |(F+G-2*H)*R| ≤ 54*K*s^3*p := by
    rw [abs_mul]
    exact mul_le_mul h₃ hp (abs_nonneg _) (by positivity)
  have he := (abs_add_le _ _).trans (add_le_add hb hc)
  rw [← two_mul] at he
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ha he)) hd))
  ring

def major (K T s E E₁ E₂ p : ℝ) (x : Point 2) :=
  2*T*(K*(2*E))*weight 0 2 x + 2*T*bandCost K s E₁ E₂ p*weight (2-16*s) 2 x

theorem reflected (h : Uniform d κ K) (hc : |c| ≤ κ) (hs : 0 < s) (hs' : s ≤ 1/8)
    (hT : 0 < T) (hE : 0 ≤ E) (hp : 0 ≤ p)
    {P Q R : Point 2 → ℝ} (hv : Control s E E₁ E₂ P Q R) (hw : ∀ x, |R x| ≤ p)
    (x : Point 2) :
    |inside d T (shape d c s) x * P x + inside d T (shape d (-c) s) x * Q x -
      2*(inside d T (cap d 0) x * R x)| ≤ major K T s E E₁ E₂ p x := by
  let r := radius x
  let F := fun c => face d (shape d c s) r
  let H := face d (cap d 0) r
  let v := F c * P x + F (-c) * Q x - 2*(H * R x)
  have hr : 0 ≤ r := sqrt_nonneg _
  have hK := h.pos
  have hn := band_nonneg hK hs hp E₁ E₂
  have h₁ : 0 ≤ 2*T*(K*(2*E))*weight 0 2 x :=
    mul_nonneg (by positivity) (weight_nonneg _ _ _)
  have h₂ : 0 ≤ 2*T*bandCost K s E₁ E₂ p*weight (2-16*s) 2 x :=
    mul_nonneg (by positivity) (weight_nonneg _ _ _)
  have he : inside d T (shape d c s) x * P x + inside d T (shape d (-c) s) x * Q x -
      2*(inside d T (cap d 0) x * R x) = T*v/r := by
    unfold v F H inside r
    ring
  rw [he,major]
  rcases lt_or_ge r 2 with hr'|hr'
  · have hcos : |-c| ≤ κ := (abs_neg _).trans_le hc
    have hz : Radial.z r = axis x := Radial.z_axis _
    rcases le_total (axis x) (3*s) with ha|ha
    · refine le_add_of_nonneg_of_le h₁ ?_
      have hb := hz.trans_le ha
      have hh : r ∈ Ico (0:ℝ) 2 := ⟨hr,hr'⟩
      obtain ⟨h₀,hf,hj⟩ := h.strip hc hs hh hb
      have hg := (h.strip hcos hs hh hb).2.1
      obtain ⟨hP,hQ,hR⟩ := hv.near x hr'.le ha
      exact shell_cost (by linarith only [hs'] : 0 ≤ 2-16*s)
        ⟨Seam.narrow hh hb hs,hr'.le⟩ hn (combine hK hs h₀ hf hg hj hP hQ hR (hw x)) hT.le
    refine le_add_of_le_of_nonneg ?_ h₂
    have hb := ha.trans_eq hz.symm
    obtain ⟨hP,hQ⟩ := hv.far x hr'.le ha
    have hH : |H| ≤ K := (h.cap (abs_zero.trans_le ((abs_nonneg _).trans hc)) hs
      (by linarith only [hs'])).size _ hr
    have hF : F c = H := Seam.face_far (hc.trans_lt h.angle) hs hr hb _
    have hG : F (-c) = H := Seam.face_far (hcos.trans_lt h.angle) hs hr hb _
    have hq : v = H*((P x-R x)+(Q x-R x)) := by unfold v; rw [hF,hG]; ring
    have hv' : |v| ≤ K*(2*E) := by
      rw [hq,abs_mul,two_mul]
      exact mul_le_mul hH ((abs_add_le _ _).trans (add_le_add hP hQ)) (abs_nonneg _) hK.le
    exact disk_cost hr (by positivity) hv' hT.le (fun h' => False.elim (hr'.not_ge h'))
  have hv' : v = 0 := by simp [v,F,H,face,ite_eq_right hr'.not_gt]
  rw [hv',mul_zero,zero_div,abs_zero]
  exact add_nonneg h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mass
end
