module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Strong
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Shell
import Mathlib.Tactic.Ring

/-! Combine the four pressure estimates using either of two separating
surfaces. Fixing one surface suppresses its interaction between the two
sides, ising-ii/center.md, lines 20–49 and os/vector/bridge.md, lines 40–48. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Filter
open scoped Topology

open MeasureTheory LeeYang
open PhaseDiagram
open PhaseDiagram.Infrared (Generator planeGenerator)
open PhaseDiagram.Length (pole)
open scoped InnerProductSpace

variable {I E : Type*} {N : ℕ+} {a j : Fin N} {r f g : I → ℝ} {s t : ℝ}
    {H U : (I → Spin N) → ℝ}

variable [Fintype I] [DecidableEq I] [Fintype E] {S D : Finset I}
    {u v : E → I} {J : E → ℝ} {V : (I → Spin N) → ℝ} {B M : ℝ}

omit [DecidableEq I] in
theorem allowed_zero (a : Fin N) : Allowed a (0 : (I → Spin N) → ℝ) := by
  refine ⟨0,0,0,by simp,by simp,?_⟩
  simp [linearField]

omit [DecidableEq I] in
theorem Allowed.add (hu : Allowed a U) (hv : Allowed a V) : Allowed a (U+V) := by
  obtain ⟨h,A,z,hA,ha,hU⟩ := hu
  obtain ⟨k,C,w,hC,hc,hV⟩ := hv
  refine ⟨h+k,A+C,z+w,fun i l => add_nonneg (hA i l) (hC i l),
    fun i => by simp [ha,hc],fun σ => ?_⟩
  simp only [Pi.add_apply,hU,hV,linearField,add_mul,Finset.sum_add_distrib]
  ring

omit [DecidableEq I] [Fintype I] in
theorem Fixed.add (hu : Fixed a j U) (hv : Fixed a j V) : Fixed a j (U+V) :=
  fun r t σ => congrArg₂ (· + ·) (hu r t σ) (hv r t σ)

structure Separates (u v : E → I) (D S : Finset I) (U V : (I → Spin N) → ℝ) : Prop where
  cut : Cuts u v D S
  left : Inside D U
  right : Outside D V
  freeLeft : Outside S U
  freeRight : Outside S V

variable {T L : Finset I} {A l : ℝ}

theorem Separates.high (h : Separates u v D S U V)
    (hb : Bounded u v J B) (hJ : ∀ e, 0 ≤ J e) (hB : 0 ≤ B) (j : Fin N)
    (hU : Continuous U) (hV : Continuous V)
    (hS : (S.card : ℝ) ≤ A) (hf : ∀ i ∈ S, f i = M) :
    |ratio (fun W => Real.log (partition (potential u v J j f W))) U V| ≤
      4 * (B * A * (Real.exp (2*B) * lock j M)) := by
  refine (h.cut.strong hb hJ hB j hU hV h.left h.right h.freeLeft h.freeRight hf).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hB)
      (mul_nonneg (Real.exp_pos _).le (lock_nonneg _ _))) (by norm_num)

theorem separated_bound (h₁ : Separates u v D S U V) (h₂ : Separates u v L T U V)
    (hb : Bounded u v J B) (hJ : ∀ e, 0 ≤ J e) (hB : 0 ≤ B)
    (haj : a ≠ j) (hU : Allowed a U) (hV : Allowed a V)
    (hu : Fixed a j U) (hv : Fixed a j V)
    (hs : ∀ i ∈ S, r i = 1) (ht : ∀ i ∈ T, r i = 0)
    (hS : (S.card : ℝ) ≤ A) (hT : (T.card : ℝ) ≤ A)
    (hl : 0 < l) (hm : l ≤ M) :
    |ratio (fun W => Real.log (partition (fun σ => exchange u v J σ + W σ))) U V| ≤
      4 * (cost u v J r * (Real.log M - Real.log l)^2 + A * (l+l)) +
        3 * (4 * (B * A * (Real.exp (2*B) * lock j M))) := by
  let P := pressure u v J j (indicator S) (indicator T)
  have hS' (i : I) (hi : i ∈ S) : i ∉ T := fun h =>
    one_ne_zero ((hs i hi).symm.trans (ht i h))
  have hT' (i : I) (hi : i ∈ T) : i ∉ S := fun h => hS' i h hi
  have hc (t : ℝ) : |ratio (fun W => P W M t) U V| ≤
      4 * (B * A * (Real.exp (2*B) * lock j M)) := by
    simp only [P,pressure_eq_log]
    exact h₁.high hb hJ hB j hU.admits.1 hV.admits.1 hS
      (fun i hi => by simp [indicator,hi,hS' i hi])
  have hd (t : ℝ) : |ratio (fun W => P W t M) U V| ≤
      4 * (B * A * (Real.exp (2*B) * lock j M)) := by
    simp only [P,pressure_eq_log]
    exact h₂.high hb hJ hB j hU.admits.1 hV.admits.1 hT
      (fun i hi => by simp [indicator,hi,hT' i hi])
  have hz : Fixed a j (0 : (I → Spin N) → ℝ) := fun _ _ _ => rfl
  have he := ratio_rectangle (P := P) (X := U) (Y := V)
    (shell_bound u v hJ haj (allowed_zero _) hz hs ht hS hT hl hm)
    (shell_bound u v hJ haj (hU.add hV) (hu.add hv) hs ht hS hT hl hm)
    (shell_bound u v hJ haj hU hu hs ht hS hT hl hm)
    (shell_bound u v hJ haj hV hv hs ht hS hT hl hm)
    (hc M) (hd l) (hc l)
  have h0 (W : (I → Spin N) → ℝ) :
      field u v J j (indicator S) (indicator T) 0 0 W =
        fun σ => exchange u v J σ + W σ := by
    funext σ
    simp [field]
  simpa only [P,pressure,h0] using he

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
