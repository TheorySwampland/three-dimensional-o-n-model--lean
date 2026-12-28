module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment

/-! From the long-interval estimate on periodic charts to the
power bound for the least uniform field price. The margins are
chosen before the physical radius and can depend on the length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

open Filter MeasureTheory NonGaussian Budget StatisticalMechanics.PhaseDiagram
open Critical (slidingConstant)
open Scaling.Thermal.Length (X)
open Region.Sparse (Rare)
open Scaling.Thermal.Length.Weak (ghost erase)
open Scaling.Thermal.Length.Source (table)
local notation "χ" => dyadicLog (X betaChi)

variable {l k₀ J : ℕ} {δ α τ a K θ : ℝ} {W : ℕ → Prop}

/-- The mass on the erased graph factors into the original physical
response sum and the successive ratios of integrated masses. The ratio
identity remains valid for an empty window or a vanishing mass. -/
theorem retention {I E Ω : Type} [Fintype I] [Fintype E] [DecidableEq I]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Bridge.Graph I E) (S : Finset I) {h v : ℝ} (hh : 0 ≤ h)
    {q : I → ℝ} (hq : 0 ≤ q) (x : I) (T : Finset I)
    {loc : I → Site} {loc' : Option I → Site} (hloc : ∀ i, loc' (some i) = loc i)
    {Y : ℕ → ℝ} {N k : ℕ} {r A : ℝ} {L : List Budget.Segment}
    (hL : Admissible Y α k₀ k J N L) (hr : 0 ≤ r)
    (F D : Budget.Segment → Ω → Height.Wave.Space → ℝ) :
    let M := Height.mass μ T (Bridge.ordinary G q x) r L (Height.test loc K A F D)
    Height.total μ (T.image some)
      (Bridge.ordinary (ghost G S hh) (erase * table q v) (some x))
      (Height.weight r L (Height.test loc' K A F D)) =
    (∏ i ∈ Finset.range L.length, M (i+1) / M i) *
      ENNReal.ofReal (∑ b ∈ T, Bridge.response G q x b) := by
  intro M
  have h₀ : M 0 = ENNReal.ofReal (∑ b ∈ T, Bridge.response G q x b) := by
    simp only [M,Height.mass_zero,Bridge.ordinary_total G hq,
      ENNReal.ofReal_sum_of_nonneg (fun b _ => Bridge.response_nonneg G q x b)]
  have he := ratio_product (M := M) (h₀.trans_ne ENNReal.ofReal_ne_top)
    (Height.mass_decreasing hL hr)
  rw [Erase.total G S hh q v x T hloc L,← h₀,← he]
  simp only [M,Height.mass,List.take_length]

theorem margin (l R H : ℕ) (hθ : 0 < θ) :
    ∃ g : ℕ, 2 ≤ g ∧ R ≤ g ∧ 1000 ≤ 2^(g-2) ∧ H ≤ 2^(g-2) ∧
      3 ≤ θ * (2:ℝ)^(g-2) ∧ l+5 ≤ 2^g ∧ slidingConstant ≤ (2:ℝ)^g := by
  obtain ⟨g,hg,h₁,h₂,h₃⟩ := Surface.Layout.margin hθ
    (H + l + 5 + ⌈slidingConstant⌉₊)
  have h₄ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show g-2 ≤ max g R - 2 by omega)
  have h₅ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show g-2 ≤ max g R by omega)
  refine ⟨max g R,by omega,le_max_right ..,h₁.trans h₄,by omega,?_,by omega,?_⟩
  · exact h₃.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₄) hθ.le)
  have hx : ⌈slidingConstant⌉₊ ≤ 2^(max g R) := by omega
  exact (Nat.le_ceil _).trans (by exact_mod_cast hx)

/-- Once a local interval estimate holds on a common set of records,
the retained mass bound is valid for every list selected inside the
corresponding dyadic range. -/
theorem intervals_of_price {k : ℕ} (hl : 4 ≤ l) (hK : 2 ≤ K)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hτ : τ ≤ 1) (hθ : 0 < θ)
    (hsm : θ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (he : Retain.Estimate W α τ K θ k₀ k J) :
    ∃ I g : ℕ, 1 ≤ g ∧ ∀ s : ℕ, 1 ≤ s → 1 < Region.price l s →
      let n := Nat.log 2 s
      ∀ m : ℕ, m+g ≤ n → ∀ L : List Budget.Segment,
      Admissible χ α k₀ k J (n-g) L →
      (∀ b ∈ L, b.long = true ∧ m+g ≤ b.u ∧ W b.v) →
      ∃ U : ℝ, U ≤ (2:ℝ)^((12*θ/Real.log 2) * L.length) ∧
        Region.price l s / Region.price l (2^m) ≤
          12644352 * U * ((↑(2^m:ℕ):ℝ)/s) * (X betaChi s / X betaChi (2^m)) *
            ((L.drop I).map (Long.cost (XY.freeState betaChi) τ k)).prod := by
  obtain ⟨I,R,H,he⟩ := he
  obtain ⟨g,hg,hR,h₀,hH,hd,hfit,hslide⟩ := margin l R H hθ
  refine ⟨I,g,by omega,?_⟩
  intro s hs hhigh n m hm L hL hb
  have hn : 2^n ≤ s := Nat.pow_log_le_self 2 (Nat.ne_of_gt hs)
  have hm' : 2^(m+g) ≤ s :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm).trans hn
  have hf : (l+5)*2^m ≤ 2^(m+g) := by
    rw [add_comm m g,pow_add]
    exact Nat.mul_le_mul_right _ hfit
  have hs' := ((Nat.mul_le_mul_right _ (by omega : l+2 ≤ l+5)).trans hf).trans hm'
  have hx : slidingConstant * (↑(2^m : ℕ) : ℝ) ≤ s := by
    refine (mul_le_mul_of_nonneg_right hslide (Nat.cast_nonneg _)).trans ?_
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add,add_comm]
    exact_mod_cast hm'
  have hu (b) (h : b ∈ L) := (hb b h).2.1
  have hlong (b) (h : b ∈ L) := (hb b h).1
  have ht := Surface.Layout.of_record hL hk₀ hk hθ.le hsm hg h₀ hd hn hm hu
  have hL' := hL.mono (by omega : n-g ≤ n-(g-2))
  have hroom := Surface.Layout.room (by omega : g ≤ n) hn hH
  have hstep := he ht hL' (fun e h =>
    ⟨hlong e h,(hb e h).2.2,by
      have := hu e h
      have := (hL.valid e h).lt hk₀ hk
      omega⟩) hroom
  refine ⟨Height.Wave.U θ k₀ L,(Segment.height θ k₀ hlong).le,?_⟩
  exact schedule_price hl (one_le_pow₀ one_le_two) hs' hx hhigh hf hu hL' ht
    (by norm_num : (7:ℝ) ≤ 7) hK (by linarith only [hτ] : 0 ≤ 1-τ/2)
    (fun e _ => cost_pos τ k e) hstep

theorem intervals {k : ℕ} (hl : 4 ≤ l) (hK : 2 ≤ K)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hτ : τ ≤ 1) (hθ : 0 < θ)
    (hsm : θ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (he : Retain.Estimate W α τ K θ k₀ k J) :
    ∃ I g : ℕ, 1 ≤ g ∧ ∀ s : ℕ, Region.Record l s δ →
      let n := Nat.log 2 s
      ∀ m : ℕ, m+g ≤ n → ∀ L : List Budget.Segment,
      Admissible χ α k₀ k J (n-g) L →
      (∀ b ∈ L, b.long = true ∧ m+g ≤ b.u ∧ W b.v) →
      ∃ U : ℝ, U ≤ (2:ℝ)^((12*θ/Real.log 2) * L.length) ∧
        Region.price l s / Region.price l (2^m) ≤
          12644352 * U * ((↑(2^m:ℕ):ℝ)/s) * (X betaChi s / X betaChi (2^m)) *
            ((L.drop I).map (Long.cost (XY.freeState betaChi) τ k)).prod := by
  obtain ⟨I,g,hg,h⟩ := intervals_of_price hl hK hk₀ hk hτ hθ hsm he
  exact ⟨I,g,hg,fun s hs => h s hs.pos hs.high⟩

theorem bound (hl : 4 ≤ l) (hδ : δ ≤ 1) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hα : 0 < α) (hαδ : α < δ) (hτ : 0 ≤ τ) (hτα : τ < α)
    (hK : 2 ≤ K) (hk₀ : 0 < k₀) (hθ : 0 < θ)
    (hsm : θ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hr : Rare l δ a {v | IsRecord χ (1+α) v ∧ ¬W v})
    (he : ∃ᶠ k : ℕ in atTop, Retain.Estimate W α τ K θ k₀ k J) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 1 ≤ s → Region.price l s ≤ C * (s:ℝ)^δ := by
  refine Segment.price hl hδ ha ha' hα hαδ hτ hτα (12*θ/Real.log 2) ?_
  refine (he.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro k ⟨h,hk⟩
  obtain ⟨I,g,hg,h'⟩ := intervals (δ := δ) hl hK hk₀ hk
    (hτα.le.trans (hαδ.le.trans hδ)) hθ hsm h
  refine ⟨k₀,J,I,g,12644352,W,hg,by norm_num,hr,Eventually.of_forall ?_⟩
  intro s hs n N m _ _ hm _
  exact h' s hs m hm

theorem of_family (hl : 4 ≤ l) (hδ : δ ≤ 1) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hα : 0 < α) (hαδ : α < δ) (hτ : 0 ≤ τ) (hτα : τ < α)
    (hr : Rare l δ a {v | IsRecord χ (1+α) v ∧ ¬W v})
    (he : ∀ᶠ K : ℝ in atTop, ∀ᶠ k₀ : ℕ in atTop, ∃ (θ : ℝ) (J : ℕ),
      0 < θ ∧ θ + 1/(k₀:ℝ)^2 ≤ 1/1000000 ∧
      ∀ᶠ k : ℕ in atTop, Retain.Estimate W α τ K θ k₀ k J) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 1 ≤ s → Region.price l s ≤ C * (s:ℝ)^δ := by
  obtain ⟨K,hK,h⟩ := ((eventually_ge_atTop 2).and he).exists
  obtain ⟨k₀,hk₀,θ,J,hθ,hsm,he'⟩ := ((eventually_gt_atTop 0).and h).exists
  exact bound hl hδ ha ha' hα hαδ hτ hτα hK hk₀ hθ
    (hsm.trans (by norm_num)) hr he'.frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal
