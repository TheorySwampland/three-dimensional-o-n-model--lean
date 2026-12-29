module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line.Rectangle
public import UniqueCFT.Entropy.Pulse.Short.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Place the finite probes of one physical rectangle pair at the
prescribed pitch. Only the information with the earlier probes on the
same side is charged against the retained reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Set
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (lineBox lineBox_disjoint)
open UniqueCFT.Entropy.Pulse.Short (ExteriorBound)
open Window.Pulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {C : ℝ}

theorem physical_copies (hΩ : ‖Ω‖ = 1) (hc : FiniteChain Ω) (hm : PlanarLocal M)
    (hr : PlanarRigid Ω M) (hC : 0 ≤ C) (he : ExteriorBound Ω M C) :
    Line.Copies (probes Ω M) (2*C) 0 := by
  intro D hD v hv W n hn hfit
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let p := D^2 + 20*D
  let x (i : ℕ) := i * p
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hp : 0 ≤ p := by unfold p; positivity
  have hgap (i j : ℕ) (hj : j < i) : x j + D^2 ≤ x i - D := by
    have hj' : (j:ℝ)+1 ≤ i := by exact_mod_cast hj
    unfold x
    linarith only [mul_le_mul_of_nonneg_right hj' hp,hD',show p = D^2+20*D from rfl]
  have hbound (i : ℕ) (hi : i ≤ m) : x i + D^2 ≤ W := by
    have hi' : (i:ℝ)+1 ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hi
    unfold x
    linarith only [hfit,mul_le_mul_of_nonneg_right hi' hp,hD',show p = D^2+20*D from rfl]
  choose F G hF hG hu hl hv' using fun i => probes_at hΩ hr hv (x i)
  have hsep (i j : ℕ) (hj : j < i) (y : ℝ) :
      Disjoint (lineBox (x j) y (D^2) D) (lineBox (x i) y (D^2) D) := by
    refine Set.disjoint_left.mpr fun z hj' hi => ?_
    linarith only [(show z.re < x j + D^2 from hj'.2.1),
      (show x i < z.re from hi.1),hgap i j hj,hD']
  have hFF i j (hj : j < i) : Apart (F j) (F i) :=
    (hm.locality (hsep i j hj (-D))).mono (hu j) (hu i)
  have hGG i j (hj : j < i) : Apart (G j) (G i) :=
    (hm.locality (hsep i j hj 2)).mono (hl j) (hl i)
  have hFG (i j : ℕ) : Apart (F i) (G j) :=
    (hm.locality (parallel_disjoint (x i) (x j) D (D^2))).mono (hu i) (hl j)
  let B := joinedPrefix G m
  have hBF (i : ℕ) : Apart B (F i) :=
    prefix_le fun j _ => (hFG i j).symm
  have hside (i : ℕ) (hi : i ≤ m) (y : ℝ) :
      lineBox (x i) y (D^2) D ⊆ lineBox 0 y W D := by
    rintro z ⟨h₁,h₂,h₃,h₄⟩
    have hx : 0 ≤ x i := mul_nonneg (Nat.cast_nonneg _) hp
    exact ⟨hx.trans_lt h₁,by linarith only [h₂,hbound i hi],h₃,h₄⟩
  refine ⟨prefixInfo Ω F B,previousInfo Ω F,rfl,?_,?_⟩
  · exact ⟨joinedPrefix F m,B,prefix_factor hΩ hF (fun i _ => hFF i),prefix_factor hΩ hG (fun i _ => hGG i),
      prefix_le (fun i hi => (hu i).trans (hm.isotone (hside i hi (-D)))),
      prefix_le (fun i hi => (hl i).trans (hm.isotone (hside i hi 2))),le_rfl⟩
  intro i hi
  have hchain := prefix_chain hΩ hc hF (fun k _ => hFF k) (fun j _ => hBF j) (i := i)
  have hbig : G i ≤ B := le_prefix (Nat.le_of_lt_succ hi)
  have hnext : v ≤ nextInfo Ω F B i := by
    cases i with
    | zero => exact (hv' 0).trans ((hF 0).mutual_mono hΩ hbig (hBF 0).symm)
    | succ i =>
      have hprev : Apart (joinedPrefix F i) (F (i+1)) :=
        prefix_le fun j hj => hFF (i+1) j (Nat.lt_succ_of_le hj)
      exact (hv' (i+1)).trans ((hF (i+1)).mutual_mono hΩ
        (hbig.trans (le_join_left ..)) ((hBF (i+1)).join_left hprev).symm)
  refine ⟨by linarith only [hchain,hnext],?_⟩
  simp only [add_zero,Real.rpow_one]
  cases i with
  | zero => exact mul_nonneg (mul_nonneg (by norm_num) hC) hD'.le
  | succ i =>
    let c := (closure (lineBox (x (i+1)-D) (-D-D) (D^2+2*D) (D+2*D)))ᶜ
    have hsub : joinedPrefix F i ≤ M c := by
      apply prefix_le
      intro j hj
      refine (hu j).trans (hm.isotone ?_)
      intro z hz hc'
      have hz' : x (i+1)-D ≤ z.re :=
        closure_minimal (s := lineBox (x (i+1)-D) (-D-D) (D^2+2*D) (D+2*D))
          (t := {u : ℂ | x (i+1)-D ≤ u.re})
          (fun _ hu' => hu'.1.le) (isClosed_le continuous_const Complex.continuous_re) hc'
      exact (not_lt_of_ge (hz'.trans' (hgap (i+1) j (Nat.lt_succ_of_le hj))))
        (show z.re < x j + D^2 from hz.2.1)
    have ha := (hm.locality (lineBox_disjoint (x (i+1)) (-D) (D^2) D hD')).mono (hu (i+1)) le_rfl
    have hb := ((hF (i+1)).mutual_mono hΩ hsub ha).trans
      (he (x (i+1)) (-D) (D^2) D D (sq_pos_of_pos hD') hD' hD' (hF (i+1)) (hu (i+1)))
    have hD₂ : D ≤ D^2 := by nlinarith only [mul_nonneg hD'.le (sub_nonneg.mpr hD)]
    rw [max_eq_left hD₂, pow_two, mul_div_cancel_right₀ _ hD'.ne'] at hb
    exact hb.trans (by linarith only [mul_le_mul_of_nonneg_left hD hC])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
