module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Lamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Rear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Strong

/-! Products of marked times with one distant endpoint.
One tolerance and one local comparison are used for every tuple
at the current scale. Both resulting prices contain the original
leg of the distant endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Chain
open Adaptive (distance distance_nonneg tupleCost padUnit weakPrice_nonneg weakPrice
  odd_lapse spaced_perm spaced_mono weakPrice_perm_le)
open StatisticalMechanics.PhaseDiagram XY
open Relative.Weak (Spaced)
open Relative.Probe (frame)
open NearLeg (width width_pos)
open Qualification (amplitude amplitude_pos)
open Threshold (axial axial_pos boxDensity boxDensity_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ A : ℝ} {M : ℕ}

theorem word_radius {I : Type} {r : I → ℝ} (hr : 0 ≤ r) (hq : r ≤ 1) (u t : I)
    (L : List I) {F B : ℝ} (hB : 0 < Real.sqrt (r t) →
      Real.sqrt (r u) * F ≤ B / Real.sqrt (r t)) (hB₀ : 0 ≤ B) :
    Real.sqrt (r u) * Real.sqrt (r t) * (L.map r).prod * F ≤ B := by
  have hP : 0 ≤ (L.map r).prod ∧ (L.map r).prod ≤ 1 := by
    induction L with
    | nil => simp
    | cons z L ih =>
      rw [List.map_cons,List.prod_cons]
      have h₁ : 0 ≤ r z := hr z
      have h₂ : r z ≤ 1 := hq z
      exact ⟨mul_nonneg h₁ ih.1,(mul_le_mul h₂ ih.2 ih.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hu := Real.sqrt_nonneg (r u)
  rcases (Real.sqrt_nonneg (r t)).eq_or_lt with h | h
  · rw [← h,mul_zero,zero_mul,zero_mul]; exact hB₀
  · calc _ = Real.sqrt (r t) * (Real.sqrt (r u) * F) * (L.map r).prod := by ring
      _ ≤ Real.sqrt (r t) * (B / Real.sqrt (r t)) * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hB h) h.le) hP.2 hP.1 (by positivity)
      _ = B := by field_simp

theorem priced_far (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (m : ℕ) (hm : Odd m)
    (h2 : 2 ≤ m) : ∃ (D D' : ℕ) (C C' C₀ : ℝ), 0 < D ∧ 0 < D' ∧ 0 < C ∧ 0 < C' ∧ 0 < C₀ ∧
      ∀ {S : Arrival} {v : ℕ} {Pool : Set S.I} {t : S.I}
        {l : ℕ} {H : ℝ}, Fit ν ρ A M S v → m ≤ v → l ≤ 2^v → Lit ν S v Pool t l H →
        (∀ j : ℕ, 4 * 2^j ≤ l → Priced ν ρ m D C S v Pool t l j (distance ν C₀ l H)) ∧
          (4 ≤ l → Paired ν m D' C' S Pool t l (distance ν C₀ l H)) := by
  obtain ⟨D₁,C₁,hD₁,hC₁,hd₁,hF⟩ := Relative.Weak.full hν m
  obtain ⟨C₀,hC₀,hre⟩ := rear hν hρ hρ' h2 hC₁ hd₁ hF
  obtain ⟨B,C,hB,hC,hsep⟩ := separate_of hν hρ hρ' m
  refine ⟨D₁*B,D₁,C,2*(m+1),C₀,Nat.mul_pos hD₁ hB,hD₁,hC,by positivity,hC₀,?_⟩
  intro S v Pool t l H hfit hmV hlV hL
  obtain ⟨δ,hδ,hpr,hsafe⟩ := hfit.safe
  have hq1 := hfit.ready.upper
  set J := state S S.q
  have hx₀ := distance_nonneg hν hC₀.le hL.nonneg l
  set x := distance ν C₀ l H
  have hV := amplitude_pos hν (l/4)
  have hg := axial_pos hν l
  have hself (z : S.I) (hz : z ∈ Pool) : S.loc z ∈ frame S.o v := by
    have := hL.inside z hz 0 (by rw [norm_zero]; positivity)
    rwa [add_zero] at this
  have hinside {w X Y : List S.I} (hwP : ∀ z ∈ w, z ∈ Pool) (hp : w.Perm (X++Y)) :
      ∀ z ∈ X.map S.loc ++ Y.map S.loc, z ∈ frame S.o v := by
    rw [← List.map_append]
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact hself y (hwP y (hp.mem_iff.mpr hy))
  -- the readings of the undamaged state for one word
  have key {w X Y : List S.I} (hw : w.length = m) (hwP : ∀ z ∈ w, z ∈ Pool)
      (hs : Spaced (w.map S.loc) (S.loc t) (D₁*l) l) (hp : w.Perm (X++Y)) (hb : X.length = Y.length+1)
      {j : ℕ} (hj : 4*2^j ≤ l) := by
    have hp' : (w.map S.loc).Perm (X.map S.loc ++ Y.map S.loc) := by
      rw [← List.map_append]; exact hp.map _
    have hin : ∀ z ∈ X++Y, z ∈ Pool := fun z hz => hwP z (hp.mem_iff.mpr hz)
    have hlen : (X.map S.loc).length + (Y.map S.loc).length = m := by
      rw [List.length_map,List.length_map,← List.length_append,← hp.length_eq,hw]
    have heq : (X.map S.loc).length = (Y.map S.loc).length+1 := by
      rw [List.length_map,List.length_map]; exact hb
    have hXY := hinside hwP hp
    exact hre l j (X.map S.loc) (Y.map S.loc) (S.loc t) J (frame S.o v) hpr
      (hsafe m hmV l hlV) (hfit.compare.source le_rfl _ _ (hlen.le.trans hmV) heq hXY)
      (spaced_perm hs hp') hlen heq hXY (fun z hz => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact hL.inside y (hin y (List.mem_append_left _ hy)) (Pi.single 0 (l:ℤ)) (by
          rw [Pi.norm_single,Int.norm_natCast])) hj (Real.sqrt (S.q t)) H (Real.sqrt_nonneg _) hL.nonneg
      (fun z hz => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact hL.leg y (hin y (List.mem_append_left _ hy))) (fun z hz z' hz' => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        obtain ⟨y',hy',rfl⟩ := List.mem_map.mp hz'
        exact hL.mark y (hin y (List.mem_append_left _ hy)) y' (hin y' (List.mem_append_left _ hy'))
          ((spaced_perm hs hp').inward (List.mem_append_left _ hz') (List.mem_append_left _ hz) (.inl rfl)))
  have lower {r : S.I → ℝ} (hrq : r ≤ S.q) (ht : 0 < Real.sqrt (r t)) (p : XY.Charge Site) {E : ℝ}
      (hE : Real.sqrt (S.q t) * J.read p ≤ x * E) : (state S r).read p ≤ x / Real.sqrt (r t) * E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    refine le_trans ?_ hE
    rw [mul_comm]
    exact mul_le_mul (Real.sqrt_le_sqrt (hrq t)) (Mark.reading_mono S.graph hrq S.P p) ((state S r).nonneg p)
      (Real.sqrt_nonneg _)
  constructor
  · intro j hj r w u f hr hrq hw hwP hs hf hd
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
    obtain ⟨k₁,k₂⟩ := key hw hwP hs₁ hp hb hj
    refine word_radius hr hr1 u t (X++Y) (fun ht => ?_) (by positivity)
    have hsX := hsep hD₁ hfit.compare (X := X.map S.loc) (Y := Y.map S.loc) (t := (S.loc t)) (u := u)
      (f := f) (ℓ := l) (j := j) (e := x / Real.sqrt (r t)) (by positivity)
      (fun z hz => lower hrq ht _ (k₁ z hz)) (fun z hz => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        obtain ⟨hf₁,hf₂⟩ := hf y (hmem y hy)
        have h₁ := k₂ (S.loc y) (List.mem_map_of_mem hy) (f (S.loc y) - (S.loc y)) hf₂
          (hL.inside y (hwP y (hmem y hy)) _ (by
            rw [hf₂]
            have : (4:ℝ)*2^j ≤ l := by exact_mod_cast hj
            linarith [show (0:ℝ) < 2^j by positivity]))
        rw [add_sub_cancel] at h₁
        exact lower hrq ht _ h₁) hrq (spaced_perm hs hp') (by
          rw [List.length_map,List.length_map,← List.length_append,← hp.length_eq,hw])
      (by rw [List.length_map,List.length_map]; exact hb) hj
      (hinside hwP hp)
      (fun z hz => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact hf y (hmem y hy))
      (fun z hz => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact hd y (hmem y hy))
    rw [read_word hfit.indexed] at hsX
    have hle := weakPrice_perm_le (J := state S r) (f := f) (w := (S.loc u))
      (Real.sqrt_nonneg (r u)) hPu hp'
    set F := XY.fourier S.graph.charge (S.graph.weaken r)
      ((labels X / labels Y)^2 / (evaluation u * evaluation t))
    have hsX' : (1/4:ℝ)^m * (Real.sqrt (r u) * F * axial ν (2^j)) ≤ x / Real.sqrt (r t) *
        (tupleCost ν ρ m l j C * weakPrice (state S r) f (X.map S.loc) (S.loc u) (Real.sqrt (r u))
          (padUnit ν ρ j C)) := hsX
    calc Real.sqrt (r u) * F = 4^m / axial ν (2^j) *
          ((1/4:ℝ)^m * (Real.sqrt (r u) * F * axial ν (2^j))) := by
          field_simp
          rw [mul_assoc,← mul_pow]
          norm_num
      _ ≤ 4^m / axial ν (2^j) * (x / Real.sqrt (r t) * (tupleCost ν ρ m l j C *
          weakPrice (state S r) f (w.map S.loc) (S.loc u) (Real.sqrt (r u)) (padUnit ν ρ j C))) := by
        refine mul_le_mul_of_nonneg_left (hsX'.trans ?_) (by positivity)
        gcongr
      _ = _ := by ring
  · intro h4 r w u hr hrq hw hwP hs
    have hr1 := hrq.trans hq1
    refine (plain_of hfit.indexed (B := x * ((72 * amplitude ν (l/4))^(m-1) * axial ν l)) (by positivity) hr hr1 hw hm
      fun X Y hp hb z hz => ?_).trans_eq (by ring)
    have h₁ := (key hw hwP hs hp hb (j := 0) (by simpa using h4)).1 (S.loc z) (List.mem_map_of_mem hz)
    refine le_trans ?_ h₁
    exact mul_le_mul (Real.sqrt_le_sqrt (hrq t)) (Mark.reading_mono S.graph hrq S.P _) ((state S r).nonneg _)
      (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
