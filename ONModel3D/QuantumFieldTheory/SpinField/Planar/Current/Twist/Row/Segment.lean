module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Schedule

/-! In the final portion of an actual price record, the retained
increments cover the excess growth up to an arbitrarily small
linear error. The margins and number of discarded windows can
be fixed after choosing the length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment

open Filter NonGaussian Budget StatisticalMechanics.PhaseDiagram
open IntegerCharge.Growth.History (count)
open Scaling.Thermal.Length (X dyadic_upper)
open Region.Sparse (Rare)
open Critical (slidingConstant slidingConstant_pos)

variable {δ a α τ A c ε : ℝ} {l s n m k k₀ J I : ℕ} {P : ℕ → Prop}
    {L : List Budget.Segment}
local notation "χ" => dyadicLog (X betaChi)
local notation "ν" => XY.freeState betaChi

/-- The height multiplier has an exact fixed charge on lists
consisting only of long intervals. -/
theorem height (θ : ℝ) (k₀ : ℕ) (he : ∀ b ∈ L, b.long = true) :
    NonGaussian.Height.Wave.U θ k₀ L = (2:ℝ)^((12*θ / Real.log 2) * L.length) := by
  have hshort : L.filter (fun b => !b.long) = [] :=
    List.filter_eq_nil_iff.mpr fun b hb => by simp [he b hb]
  have hlong : L.filter (·.long) = L := List.filter_eq_self.mpr he
  rw [NonGaussian.Height.Wave.U,longCount,shortCount,hshort,hlong,List.length_nil,
    Nat.cast_zero,mul_zero,add_zero,Real.rpow_def_of_pos two_pos]
  have h₂ := Real.log_pos (one_lt_two : (1:ℝ) < 2)
  congr 1
  field_simp

theorem choose (ha : 0 < a) (hα : 0 < α) (hτ : 0 ≤ τ) (hτα : τ < α)
    (A : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ k₀ J I g : ℕ, 1 ≤ g →
      ∀ P : ℕ → Prop, Rare l δ a {v | IsRecord χ (1+α) v ∧ ¬ P v} →
      ∀ᶠ s : ℕ in atTop, Region.Record l s δ →
        let n := Nat.log 2 s
        let N := ⌊a * (n:ℝ)⌋₊
        ∀ m : ℕ, n-N ≤ m → m ≤ n → c * N ≤ ((n-m:ℕ):ℝ) → IsRecord χ (1+α) m →
          ∃ L : List Budget.Segment, Admissible χ α k₀ k J (n-g) L ∧
            (∀ b ∈ L, b.long = true ∧ m+g ≤ b.u ∧ P b.v) ∧
            χ n - χ m - ((n:ℝ)-m) + A * L.length - totalCost χ 0 τ (L.drop I) ≤
              (α+ε) * ((n:ℝ)-m) := by
  let C := Real.logb 2 slidingConstant
  have hx : Growth χ C := dyadic_upper ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  have hC := hx.nonneg
  have h₁ : 0 < 2+C := by positivity
  have h₂ : Tendsto (fun k : ℕ => (α-τ)*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hτα)
  filter_upwards [eventually_gt_atTop 0,h₂.eventually_ge_atTop (C/2 + A)] with k hk hpay
  intro k₀ J I g hg P hP
  let E := {v | IsRecord χ (1+α) v ∧ ¬ P v}
  let B := (2+C) * (2*(g:ℝ)+k) + I * ((k:ℝ)+C/2)
  let ζ := (ε*c/2)/(2+C)
  have hζ : 0 < ζ := by unfold ζ; positivity
  filter_upwards [hP ζ hζ, ((span_top ha).const_mul_atTop hc).eventually_ge_atTop g,
    ((span_top ha).const_mul_atTop (show 0 < ε*c/2 by positivity)).eventually_ge_atTop B]
      with s h₃ h₄ h₅ hrec
  let n := Nat.log 2 s
  let N := ⌊a * (n:ℝ)⌋₊
  change (g:ℝ) ≤ c * N at h₄
  change B ≤ ε*c/2 * N at h₅
  dsimp only
  intro m h₆ hmn hlen hm
  have hgap : m+g ≤ n := by
    have : g ≤ n-m := Nat.cast_le.mp (h₄.trans hlen)
    omega
  obtain ⟨L,hL,hp,hc'⟩ := padded hx hα hτ hk hpay hm hg hgap P k₀ J I
  refine ⟨L,hL,hp,hc'.trans ?_⟩
  have hm' : (count E m n:ℝ) ≤ ζ * N :=
    (Nat.cast_le.mpr (count_inside E h₆ le_rfl)).trans (h₃ hrec)
  have hu : (2+C) * count E m n ≤ ε*c/2 * N := by
    refine (mul_le_mul_of_nonneg_left hm' h₁.le).trans_eq ?_
    rw [← mul_assoc,show (2+C)*ζ = ε*c/2 from mul_div_cancel₀ _ h₁.ne']
  rw [Nat.cast_sub hmn] at hlen
  change α * ((n:ℝ)-m) + (2+C)*(2*g+k+(count E m n:ℝ)) + I*((k:ℝ)+C/2) ≤ _
  unfold B at h₅
  linarith only [hu,h₅,mul_le_mul_of_nonneg_left hlen hε.le]

/-- A fixed bound on logarithmic height cost per long window suffices.
The clearance, the retention threshold and the multiplicative constant
may depend on the chosen window length. -/
theorem price (hl : 4 ≤ l) (hδ : δ ≤ 1) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hα : 0 < α) (hαδ : α < δ) (hτ : 0 ≤ τ) (hτα : τ < α) (A : ℝ)
    (ht : ∃ᶠ k : ℕ in atTop,
      ∃ (k₀ J I g : ℕ) (D : ℝ) (P : ℕ → Prop), 1 ≤ g ∧ 0 ≤ D ∧
        Rare l δ a {v | IsRecord χ (1+α) v ∧ ¬ P v} ∧
        ∀ᶠ s : ℕ in atTop, Region.Record l s δ →
          let n := Nat.log 2 s
          let N := ⌊a * (n:ℝ)⌋₊
          ∀ m : ℕ, n-N ≤ m → g ≤ m → m+g ≤ n → IsRecord χ (1+α) m →
          ∀ L : List Budget.Segment, Admissible χ α k₀ k J (n-g) L →
            (∀ b ∈ L, b.long = true ∧ m+g ≤ b.u ∧ P b.v) →
            ∃ U : ℝ, U ≤ (2:ℝ)^(A * L.length) ∧
              Region.price l s / Region.price l (2^m) ≤
                D * U * ((↑(2^m:ℕ):ℝ) / s) * (X betaChi s / X betaChi (2^m)) *
                  ((L.drop I).map (Long.cost ν τ k)).prod) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℕ, 1 ≤ s → Region.price l s ≤ K * (s:ℝ)^δ := by
  let ε := (δ-α)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hαδ)
  have hη : 0 < δ-(α+ε) := by unfold ε; linarith only [hαδ]
  have hl' : 1 ≤ l := by omega
  have hδ' : 0 ≤ δ := (hα.trans hαδ).le
  obtain ⟨c,hc,hstart⟩ := Region.start hl hδ hα hαδ ha ha'
  obtain ⟨k,⟨k₀,J,I,g,D,P,hg,hD,hP,htrans⟩,hsel⟩ :=
    (ht.and_eventually (choose (l := l) (δ := δ) ha hα hτ hτα A hc hε)).exists
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (D * (4 * slidingConstant)) one_lt_two
  have hn := span_top ha
  have h₁ := hn.const_mul_atTop hc
  have h₂ := h₁.const_mul_atTop hη
  apply bounded hl' hδ'
  filter_upwards [hstart,htrans,hsel k₀ J I g hg P hP,hn.eventually_ge_atTop g,
    h₁.eventually_ge_atTop g,h₂.eventually_ge_atTop q] with s hs ht' hsel' hn' h₁' h₂' hrec
  let n := Nat.log 2 s
  let N := ⌊a * (n:ℝ)⌋₊
  obtain ⟨m,hlo,hm,hd,hrecord⟩ := hs hrec
  change n-N ≤ m at hlo
  have hgm : g ≤ m := by
    have hn₁ : g ≤ N := Nat.cast_le.mp hn'
    have hn₂ : 2*N ≤ n := by
      have hu : (N:ℝ) ≤ a * n := Nat.floor_le (by positivity)
      exact_mod_cast (show 2*(N:ℝ) ≤ n by
        linarith only [hu,mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) n),
          Nat.cast_nonneg (α := ℝ) n])
    omega
  have hmg : m+g ≤ n := by
    have : g ≤ n-m := Nat.cast_le.mp (h₁'.trans hd)
    omega
  obtain ⟨L,hL,he,hcost⟩ := hsel' hrec m hlo hm hd hrecord
  obtain ⟨U,hU,hu⟩ := ht' hrec m hlo hgm hmg hrecord L hL he
  have hbound := obstruction hl' hrec hδ' rfl hm hL (fun b hb => (he b hb).1)
    hcost hD hU hu
  apply hq.not_ge
  rw [← Real.rpow_natCast]
  rw [Nat.cast_sub hm] at hd
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two
    (h₂'.trans (mul_le_mul_of_nonneg_left hd hη.le))).trans hbound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment
