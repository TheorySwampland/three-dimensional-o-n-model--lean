module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Far
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Rear
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Plain

/-! The price of the separated tuples of light sites with a distant end. A site is light when the
leg and the marks of the distant end are bounded there in the undamaged state. The price is this
bound divided by the axial unit at the separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Relative.Weak Relative
open StatisticalMechanics.PhaseDiagram XY
open NearLeg (width width_pos)
open NearLeg.Mirror (tip)
open Qualification (amplitude amplitude_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial axial_pos boxDensity boxDensity_pos betaChi_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

/-- The leg and the marks of the end t are at most H at the sites of the pool. -/
structure Lit (ν : ProbabilityMeasure (SpinConfiguration 2)) {Λ : Finset Site} (h0 : (0:Site) ∈ Λ)
    (q : ↥Λ → ℝ) (A : Finset ↥Λ) (Pool : Set ↥Λ) (t : ↥Λ) (l : ℕ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  inside : ∀ x ∈ Pool, ∀ e : Site, ‖e‖ ≤ (l:ℝ) → x.val + e ∈ Relative.points A
  leg : ∀ x ∈ Pool, Real.sqrt (q t) * (state q h0).pair x.val t.val ≤ H
  mark : ∀ x ∈ Pool, ∀ y ∈ Pool, (l:ℝ) ≤ dist (tip l 0 y.val) x.val → Real.sqrt (q t) * (state q h0).visit x.val t.val (tip l 0 y.val) ≤
    72 * amplitude ν (l/4) * H

/-- The price of a distant end. -/
def distance (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) (l : ℕ) (H : ℝ) : ℝ :=
  C * (72 * amplitude ν (l/4) / axial ν l + 1) * (H / axial ν l)

theorem distance_nonneg (hν : IsFreeBoundaryState betaChi ν) {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (l : ℕ) :
    0 ≤ distance ν C l H := by
  have := axial_pos hν l
  have := (amplitude_pos hν (l/4)).le
  unfold distance
  positivity

/-- The price of the product of the radii of a word with one distant end. -/
theorem word_radius {Λ : Finset Site} {r : ↥Λ → ℝ} (hr : 0 ≤ r) (hq : r ≤ 1) (u t : ↥Λ)
    (L : List ↥Λ) {F B : ℝ} (hB : 0 < Real.sqrt (r t) →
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
      ∀ {Λ : Finset Site} (h0 : (0:Site) ∈ Λ) {q : ↥Λ → ℝ} {A : Finset ↥Λ} {Pool : Set ↥Λ} {t : ↥Λ}
        {l : ℕ} {H : ℝ}, 0 ≤ q → q ≤ 1 → Pristine ν q A → Lit ν h0 q A Pool t l H →
        (∀ j : ℕ, 4 * 2^j ≤ l → Priced ν ρ m D C h0 q Pool t l j (distance ν C₀ l H)) ∧
          (4 ≤ l → Paired ν m D' C' q Pool t l (distance ν C₀ l H)) := by
  obtain ⟨D₁,C₁,hD₁,hC₁,hd₁,hF⟩ := Relative.Weak.full hν m
  obtain ⟨C₀,hC₀,hre⟩ := rear hν hρ hρ' h2 hC₁ hd₁ hF
  obtain ⟨B,C,hB,hC,hsep⟩ := separate_of hν hρ hρ' m
  refine ⟨D₁*B,D₁,C,2*(m+1),C₀,Nat.mul_pos hD₁ hB,hD₁,hC,by positivity,hC₀,?_⟩
  intro Λ h0 q A Pool t l H hq hq1 hpr hL
  set J := state q h0
  have hx₀ := distance_nonneg hν hC₀.le hL.nonneg l
  set x := distance ν C₀ l H
  have hV := amplitude_pos hν (l/4)
  have hg := axial_pos hν l
  -- the readings of the undamaged state for one word
  have key {w X Y : List ↥Λ} (hw : w.length = m) (hwP : ∀ z ∈ w, z ∈ Pool)
      (hs : Spaced (w.map Subtype.val) t.val (D₁*l) l) (hp : w.Perm (X++Y)) (hb : X.length = Y.length+1)
      {j : ℕ} (hj : 4*2^j ≤ l) := by
    have hp' : (w.map Subtype.val).Perm (X.map Subtype.val ++ Y.map Subtype.val) := by
      rw [← List.map_append]; exact hp.map _
    have hin : ∀ z ∈ X++Y, z ∈ Pool := fun z hz => hwP z (hp.mem_iff.mpr hz)
    have hself (z : ↥Λ) (hz : z ∈ Pool) : z.val ∈ Relative.points A := by
      have := hL.inside z hz 0 (by rw [norm_zero]; positivity)
      rwa [add_zero] at this
    exact hre l j (X.map Subtype.val) (Y.map Subtype.val) t.val J (Relative.points A) (hpr.interior hν hq1 h0)
      (spaced_perm hs hp') (by rw [List.length_map,List.length_map,← List.length_append,← hp.length_eq,hw])
      (by rw [List.length_map,List.length_map]; exact hb) (fun z hz => by
        rw [← List.map_append] at hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact hself y (hin y hy)) (fun z hz => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact hL.inside y (hin y (List.mem_append_left _ hy)) (Pi.single 0 (l:ℤ)) (by
          rw [Pi.norm_single,Int.norm_natCast])) hj (Real.sqrt (q t)) H (Real.sqrt_nonneg _) hL.nonneg
      (fun z hz => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact hL.leg y (hin y (List.mem_append_left _ hy))) (fun z hz z' hz' => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        obtain ⟨y',hy',rfl⟩ := List.mem_map.mp hz'
        exact hL.mark y (hin y (List.mem_append_left _ hy)) y' (hin y' (List.mem_append_left _ hy'))
          ((spaced_perm hs hp').inward (List.mem_append_left _ hz') (List.mem_append_left _ hz) (.inl rfl)))
  have lower {r : ↥Λ → ℝ} (hrq : r ≤ q) (ht : 0 < Real.sqrt (r t)) (p : XY.Charge Site) {E : ℝ}
      (hE : Real.sqrt (q t) * J.read p ≤ x * E) : (state r h0).read p ≤ x / Real.sqrt (r t) * E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    refine le_trans ?_ hE
    rw [mul_comm]
    exact mul_le_mul (Real.sqrt_le_sqrt (hrq t)) (read_mono h0 hrq p) ((state r h0).nonneg p)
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
    have hW := weakPrice_nonneg (J := state r h0) (f := f) (X := w.map Subtype.val) (w := u.val)
      (Real.sqrt_nonneg (r u)) hPu
    refine odd_lapse _ hr u t w (by rwa [hw]) (by positivity) fun X Y hp hb => ?_
    have hp' : (w.map Subtype.val).Perm (X.map Subtype.val ++ Y.map Subtype.val) := by
      rw [← List.map_append]; exact hp.map _
    have hmem (z : ↥Λ) (hz : z ∈ X) : z ∈ w := hp.mem_iff.mpr (List.mem_append_left Y hz)
    have hs₁ : Spaced (w.map Subtype.val) t.val (D₁*l) l :=
      spaced_mono hs (Nat.mul_le_mul_right l (Nat.le_mul_of_pos_right D₁ hB)) (Nat.le_mul_of_pos_left l hD₁)
    obtain ⟨k₁,k₂⟩ := key hw hwP hs₁ hp hb hj
    refine word_radius hr hr1 u t (X++Y) (fun ht => ?_) (by positivity)
    have hsX := hsep hD₁ h0 (X := X.map Subtype.val) (Y := Y.map Subtype.val) (t := t.val) (u := u)
      (f := f) (ℓ := l) (j := j) (e := x / Real.sqrt (r t)) (by positivity)
      (fun z hz => lower hrq ht _ (k₁ z hz)) (fun z hz => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        obtain ⟨hf₁,hf₂⟩ := hf y (hmem y hy)
        have h₁ := k₂ y.val (List.mem_map_of_mem hy) (f y.val - y.val) hf₂
          (hL.inside y (hwP y (hmem y hy)) _ (by
            rw [hf₂]
            have : (4:ℝ)*2^j ≤ l := by exact_mod_cast hj
            linarith [show (0:ℝ) < 2^j by positivity]))
        rw [add_sub_cancel] at h₁
        exact lower hrq ht _ h₁) hr hr1 (spaced_perm hs hp') (by
          rw [List.length_map,List.length_map,← List.length_append,← hp.length_eq,hw])
      (by rw [List.length_map,List.length_map]; exact hb) hj
      (fun z hz => by
        rcases List.mem_append.mp hz with h | h <;>
        · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h
          exact y.property)
      (fun z hz => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact hf y (hmem y hy))
      (fun z hz => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact hd y (hmem y hy))
    rw [read_word h0] at hsX
    have hle := weakPrice_perm_le (J := state r h0) (f := f) (w := u.val)
      (Real.sqrt_nonneg (r u)) hPu hp'
    set F := XY.fourier (freeGraph betaChi_pos.le Λ).charge ((freeGraph betaChi_pos.le Λ).weaken r)
      ((labels X / labels Y)^2 / (evaluation u * evaluation t))
    have hsX' : (1/4:ℝ)^m * (Real.sqrt (r u) * F * axial ν (2^j)) ≤ x / Real.sqrt (r t) *
        (tupleCost ν ρ m l j C * weakPrice (state r h0) f (X.map Subtype.val) u.val (Real.sqrt (r u))
          (padUnit ν ρ j C)) := hsX
    calc Real.sqrt (r u) * F = 4^m / axial ν (2^j) *
          ((1/4:ℝ)^m * (Real.sqrt (r u) * F * axial ν (2^j))) := by
          field_simp
          rw [mul_assoc,← mul_pow]
          norm_num
      _ ≤ 4^m / axial ν (2^j) * (x / Real.sqrt (r t) * (tupleCost ν ρ m l j C *
          weakPrice (state r h0) f (w.map Subtype.val) u.val (Real.sqrt (r u)) (padUnit ν ρ j C))) := by
        refine mul_le_mul_of_nonneg_left (hsX'.trans ?_) (by positivity)
        gcongr
      _ = _ := by ring
  · intro h4 r w u hr hrq hw hwP hs
    have hr1 := hrq.trans hq1
    refine (plain_of h0 (B := x * ((72 * amplitude ν (l/4))^(m-1) * axial ν l)) (by positivity) hr hr1 hw hm
      fun X Y hp hb z hz => ?_).trans_eq (by ring)
    have h₁ := (key hw hwP hs hp hb (j := 0) (by simpa using h4)).1 z.val (List.mem_map_of_mem hz)
    refine le_trans ?_ h₁
    exact mul_le_mul (Real.sqrt_le_sqrt (hrq t)) (read_mono h0 hrq _) ((state r h0).nonneg _)
      (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
