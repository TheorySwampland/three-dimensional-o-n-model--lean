module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Auxiliary

/-! Separated odd tuples of marked times with a local endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Chain
open Adaptive (auxiliary_full tupleCost padUnit weakPrice_nonneg weakPrice
  odd_lapse spaced_perm spaced_mono weakPrice_perm_le)
open StatisticalMechanics.PhaseDiagram XY
open Relative.Weak (Spaced)
open Relative.Probe (frame)
open NearLeg (width width_pos)
open Qualification (amplitude amplitude_pos)
open Threshold (axial axial_pos boxDensity boxDensity_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}
open Arrival

theorem priced_local (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (m : ℕ) (hm : Odd m) : ∃ (D : ℕ) (C e : ℝ), 0 < D ∧ 0 < C ∧ 0 < e ∧
      ∀ {S : Arrival} {v : ℕ}, Indexed S → S.q ≤ 1 → Comparable ν S v → m ≤ v →
        ∀ t ∈ S.panel v, ∀ l j, 4 * 2^j ≤ l →
          Priced ν ρ m D C S v (S.panel v : Set S.I) t l j e := by
  obtain ⟨D₁,C₁,hD₁,hC₁,hd₁,hF⟩ := Relative.Weak.full hν m
  obtain ⟨C₂,hC₂,hA⟩ := auxiliary_full hν hρ hρ' hC₁ hd₁ hF
  obtain ⟨B,C,hB,hC,hsep⟩ := separate_of hν hρ hρ' m
  let x := 2 * max C₁ C₂
  have hx : 0 < x := mul_pos zero_lt_two (lt_of_lt_of_le hC₂ (le_max_right _ _))
  refine ⟨D₁*B,C,x,Nat.mul_pos hD₁ hB,hC,hx,?_⟩
  intro S v hi hq1 hc hmV t ht l j hj r w u f hr hrq hw hwP hs hf hd
  have hV := amplitude_pos hν (l/4)
  have hg := axial_pos hν l
  have hr1 := hrq.trans hq1
  have hT : 0 ≤ tupleCost ν ρ m l j C := by
    have := (axial_pos hν (2^j)).le
    have := (width_pos hν ρ j).le
    have := (boxDensity_pos hν (show 0 < 2^j by positivity)).le
    have := (boxDensity_pos hν hs.pos).le
    unfold tupleCost padUnit
    positivity
  have hU := axial_pos hν (2^j)
  have hPu : 0 ≤ padUnit ν ρ j C := by
    have := (width_pos hν ρ j).le
    have := (boxDensity_pos hν (show 0 < 2^j by positivity)).le
    unfold padUnit
    positivity
  have hW := weakPrice_nonneg (J := state S r) (f := f) (X := w.map S.loc) (w := (S.loc u))
    (Real.sqrt_nonneg (r u)) hPu
  refine odd_lapse _ hr u t w (by rwa [hw]) (by positivity) fun X Y hp hb => ?_
  have hp' : (w.map S.loc).Perm (X.map S.loc ++ Y.map S.loc) := by
    rw [← List.map_append]; exact hp.map _
  have hmem (z : S.I) (hz : z ∈ X) : z ∈ w := hp.mem_iff.mpr (List.mem_append_left Y hz)
  have hs₁ : Spaced (w.map S.loc) (S.loc t) (D₁*l) l :=
    spaced_mono hs (Nat.mul_le_mul_right l (Nat.le_mul_of_pos_right D₁ hB)) (Nat.le_mul_of_pos_left l hD₁)
  have hlength : (X.map S.loc).length + (Y.map S.loc).length = m := by
    rw [List.length_map,List.length_map,← List.length_append,← hp.length_eq,hw]
  have hbal : (X.map S.loc).length = (Y.map S.loc).length + 1 := by
    rw [List.length_map,List.length_map]; exact hb
  have hXY := labels_inside (S := S) (v := v) hwP hp
  have hsource := hc.source hrq _ _ (hlength.le.trans hmV) hbal hXY
  have key {b : Site} {A L : ℝ} (hA₀ : A ≤ max C₁ C₂) (hL : 0 ≤ L)
      (hb : b ∈ frame S.o v)
      (h : Dipole.corr ν (Relative.Weak.source (X.map S.loc) (Y.map S.loc) b (S.loc t)) ≤
        A * (72 * amplitude ν (l/4))^(m-1) * L) :
      (state S r).read (Relative.Weak.source (X.map S.loc) (Y.map S.loc) b (S.loc t)) ≤
        x * ((72 * amplitude ν (l/4))^(m-1) * L) := by
    refine (hsource b hb _ (mem_panel.mp ht)).trans ((mul_le_mul_of_nonneg_left h zero_le_two).trans ?_)
    unfold x
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    gcongr
  refine word_radius hr hr1 u t (X++Y) (fun htpos => ?_) (by positivity)
  have hsX := hsep hD₁ hc (X := X.map S.loc) (Y := Y.map S.loc) (t := S.loc t) (u := u)
    (f := f) (ℓ := l) (j := j) (e := x) hx.le
    (fun z hz => key (le_max_left _ _) hg.le (hXY _ (List.mem_append_left _ hz))
      (hF.center hν (spaced_perm hs₁ hp') hlength hbal le_rfl hz))
    (fun z hz => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      obtain ⟨hf₁,hf₂⟩ := hf y (hmem y hy)
      have hu := hA l j (X.map S.loc) (Y.map S.loc) (S.loc y) (S.loc t) (f (S.loc y) - S.loc y)
        (spaced_perm hs₁ hp') hlength hbal (List.mem_map_of_mem hy) hf₂.ge
        (by rw [hf₂]; linarith [show (0:ℝ) < 2^j by positivity]) hj
      rw [add_sub_cancel] at hu
      have := width_pos hν ρ j
      have := boxDensity_pos hν hs.pos
      exact key (le_max_right _ _) (by positivity) hf₁ hu)
    hrq (spaced_perm hs hp') hlength hbal hj hXY
    (fun z hz => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact hf y (hmem y hy))
    (fun z hz => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact hd y (hmem y hy))
  rw [read_word hi] at hsX
  have hle := weakPrice_perm_le (J := state S r) (f := f) (w := (S.loc u))
    (Real.sqrt_nonneg (r u)) hPu hp'
  set F := XY.fourier S.graph.charge (S.graph.weaken r)
    ((labels X / labels Y)^2 / (evaluation u * evaluation t))
  have hsX' : (1/4:ℝ)^m * (Real.sqrt (r u) * F * axial ν (2^j)) ≤ x *
      (tupleCost ν ρ m l j C * weakPrice (state S r) f (X.map S.loc) (S.loc u) (Real.sqrt (r u))
        (padUnit ν ρ j C)) := hsX
  refine le_trans ?_ (le_div_iff₀ htpos |>.mpr
    (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr (hr1 t))))
  calc Real.sqrt (r u) * F = 4^m / axial ν (2^j) *
        ((1/4:ℝ)^m * (Real.sqrt (r u) * F * axial ν (2^j))) := by
        field_simp
        rw [mul_assoc,← mul_pow]
        norm_num
    _ ≤ 4^m / axial ν (2^j) * (x * (tupleCost ν ρ m l j C *
        weakPrice (state S r) f (w.map S.loc) (S.loc u) (Real.sqrt (r u)) (padUnit ν ρ j C))) := by
      refine mul_le_mul_of_nonneg_left (hsX'.trans ?_) (by positivity)
      gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
