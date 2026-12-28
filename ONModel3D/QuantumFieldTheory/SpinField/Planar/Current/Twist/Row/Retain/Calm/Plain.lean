module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Price

/-!
# Odd tuples at a local terminal vertex

The ordered exchange is performed at a centre of the tuple. The
product of all residual radii pays for the radius of the selected
centre. The incoming vertex is unrestricted.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Bridge.Chain
open Adaptive (source_plain odd_lapse lapse spaced_perm)
open Relative.Probe (frame)
open Relative.Weak (Spaced)
open StatisticalMechanics.PhaseDiagram XY
open Qualification (amplitude)
open Threshold (axial)
open Arrival

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {v : ℕ}

theorem labels_inside {w X Y : List S.I} (hw : ∀ z ∈ w, z ∈ S.panel v) (hp : w.Perm (X++Y)) :
    ∀ z ∈ X.map S.loc ++ Y.map S.loc, z ∈ frame S.o v := by
  rw [← List.map_append]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact mem_panel.mp (hw x (hp.mem_iff.mpr hx))

/-- An odd tuple of later marks, for any end whose readings at the centres are at most B. -/
theorem plain_of {m : ℕ} {S : Arrival} {r : S.I → ℝ} (h0 : Indexed S) {w : List S.I} {t u : S.I}
    {B : ℝ} (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hw : w.length = m) (hm : Odd m)
    (h : ∀ X Y : List S.I, w.Perm (X++Y) → X.length = Y.length+1 → ∀ x ∈ X, Real.sqrt (r t) *
      (state S r).read (Relative.Weak.source (X.map S.loc) (Y.map S.loc) (S.loc x) (S.loc t)) ≤ B) :
    ∫ h, (w.map fun x => lapse r x h).prod ∂Marked.law S.graph r u t ≤
      2 * ((m:ℝ)+1) * B * (w.map fun x => response S.graph r u x).sum := by
  set G := S.graph
  have hres (x : S.I) : 0 ≤ response G r u x := response_nonneg ..
  have hsum : 0 ≤ (w.map fun x => response G r u x).sum := List.sum_nonneg fun y hy => by
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
    exact hres x
  refine odd_lapse _ hr0 u t w (by rwa [hw]) (by positivity) fun X Y hp hb => ?_
  have hlen : X.length + Y.length = m := by rw [← List.length_append,← hp.length_eq,hw]
  have ht0 := Real.sqrt_nonneg (r t)
  have hJ := source_plain (state S r) (X.map S.loc) (Y.map S.loc) (S.loc u) (S.loc t) ht0 (B := B)
    fun x hx => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact h X Y hp hb y hy
  rw [read_word h0,List.length_map,List.map_map] at hJ
  have hr (x : S.I) : 0 ≤ r x := hr0 x
  have hr' (x : S.I) : r x ≤ 1 := hr1 x
  have hprod : ∀ L : List S.I, 0 ≤ (L.map r).prod ∧ ∀ x ∈ L, (L.map r).prod ≤ Real.sqrt (r x) := by
    intro L
    induction L with
    | nil => simp
    | cons z L ih =>
      have h₁ : (L.map r).prod ≤ 1 := by
        rcases L with _ | ⟨y,L⟩
        · simp
        · exact (ih.2 y List.mem_cons_self).trans (Real.sqrt_le_one.mpr (hr' y))
      rw [List.map_cons,List.prod_cons]
      refine ⟨mul_nonneg (hr z) ih.1,fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · have h₂ : r x ≤ Real.sqrt (r x) := Real.le_sqrt_of_sq_le (by nlinarith [hr x,hr' x])
        exact (mul_le_of_le_one_right (hr x) h₁).trans h₂
      · exact (mul_le_of_le_one_left ih.1 (hr' z)).trans (ih.2 x hx)
  have hX : ((X ++ Y).map r).prod * (Real.sqrt (r u) *
      (X.map fun x => (state S r).pair (S.loc u) (S.loc x)).sum) ≤ (w.map fun x => response G r u x).sum := by
    have h₁ : (X.map fun x => response G r u x).sum ≤ (w.map fun x => response G r u x).sum := by
      rw [(hp.map _).sum_eq,List.map_append,List.sum_append]
      exact le_add_of_nonneg_right (List.sum_nonneg fun y hy => by
        obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
        exact hres x)
    refine le_trans ?_ h₁
    rw [← mul_assoc,← List.sum_map_mul_left]
    refine List.sum_le_sum fun x hx => ?_
    rw [response_state h0]
    have h₂ := (hprod (X++Y)).2 x (List.mem_append_left _ hx)
    have h₃ : 0 ≤ (state S r).pair (S.loc u) (S.loc x) := (state S r).nonneg _
    have h₄ := Real.sqrt_nonneg (r u)
    calc _ = Real.sqrt (r u) * ((X ++ Y).map r).prod * (state S r).pair (S.loc u) (S.loc x) := by ring
      _ ≤ Real.sqrt (r u) * Real.sqrt (r x) * (state S r).pair (S.loc u) (S.loc x) := by gcongr
  have hu0 := Real.sqrt_nonneg (r u)
  have hP := (hprod (X++Y)).1
  have hXm : ((X.length:ℕ):ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (by omega : X.length ≤ m+1)
  have hS : 0 ≤ (X.map fun x => (state S r).pair (S.loc u) (S.loc x)).sum := List.sum_nonneg fun y hy => by
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
    exact (state S r).nonneg _
  set F := XY.fourier G.charge (G.weaken r) ((labels X / labels Y)^2 / (evaluation u * evaluation t))
  have hJ' : Real.sqrt (r t) * F ≤
      2 * X.length * (B * (X.map fun x => (state S r).pair (S.loc u) (S.loc x)).sum) := hJ
  calc Real.sqrt (r u) * Real.sqrt (r t) * ((X ++ Y).map r).prod * F
      = Real.sqrt (r u) * ((X ++ Y).map r).prod * (Real.sqrt (r t) * F) := by ring
    _ ≤ Real.sqrt (r u) * ((X ++ Y).map r).prod *
          (2 * ((m:ℝ)+1) * (B * (X.map fun x => (state S r).pair (S.loc u) (S.loc x)).sum)) :=
        mul_le_mul_of_nonneg_left (hJ'.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hXm zero_le_two) (mul_nonneg hB hS))) (mul_nonneg hu0 hP)
    _ = 2 * ((m:ℝ)+1) * B * (((X ++ Y).map r).prod * (Real.sqrt (r u) *
          (X.map fun x => (state S r).pair (S.loc u) (S.loc x)).sum)) := by ring
    _ ≤ 2 * ((m:ℝ)+1) * B * (w.map fun x => response G r u x).sum :=
        mul_le_mul_of_nonneg_left hX (by positivity)

theorem paired_local (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) (hm : Odd m) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ {S : Arrival} {v : ℕ}, Indexed S →
      S.q ≤ 1 → Comparable ν S v → m ≤ v → ∀ t ∈ S.panel v, ∀ l,
        Paired ν m D C S (S.panel v : Set S.I) t l 1 := by
  obtain ⟨D,C,hD,hC,-,hF⟩ := Relative.Weak.full hν m
  refine ⟨D,2*(m+1)*(2*C),hD,by positivity,?_⟩
  intro S v h0 hu hc hmv t ht l r w u hr0 hrq hw hwP s
  have hV : 0 ≤ 72 * amplitude ν (l/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hg := Threshold.axial_nonneg hν l
  have hr1 := hrq.trans hu
  refine (plain_of h0 (B := (2*C) * (72 * amplitude ν (l/4))^(m-1) * axial ν l)
    (by positivity) hr0 hr1 hw hm fun X Y hp hb x hx => ?_).trans_eq (by ring)
  have hp' : (w.map S.loc).Perm (X.map S.loc ++ Y.map S.loc) := by
    rw [← List.map_append]; exact hp.map _
  have hlen : X.length + Y.length = m := by rw [← List.length_append,← hp.length_eq,hw]
  refine (mul_le_of_le_one_left ((state S r).nonneg _) (Real.sqrt_le_one.mpr (hr1 t))).trans ?_
  have hin := labels_inside hwP hp
  have hb' : (X.map S.loc).length = (Y.map S.loc).length+1 := by simpa using hb
  have hm' : (X.map S.loc).length + (Y.map S.loc).length = m := by simpa using hlen
  have hx' := List.mem_map_of_mem (f := S.loc) hx
  refine (hc.source hrq _ _ (hm'.trans_le hmv) hb' hin _ (hin _ (List.mem_append_left _ hx'))
    _ (mem_panel.mp ht)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (hF.center hν (spaced_perm s hp') hm' hb' le_rfl hx') zero_le_two).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
