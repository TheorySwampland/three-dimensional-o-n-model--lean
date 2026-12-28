module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Parameter
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Assembly
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.CommonHit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Assembly
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Basic

/-! The two independent bridges are tested at a single outer radius
with positive fourth deficit. The other radii need only the ordinary
root and density bounds. All endpoint tests use one finite volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Meeting

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Newton.Contact (Roots coefficient coefficient_pos parameter retained)
open Scaling.Record.Contact (mean meeting crossing_le meeting_one mean_le mean_nonneg detect_one)

variable {D K c ε ρ C : ℝ} {L : ℕ}

private theorem contact (hd : Density D c) (hc : 0 < c) (hL : 4 ≤ L)
    (hK : 0 ≤ K) (hroot : Roots D K L) (hε : 0 < ε) :
    ∃ (T J : ℕ) (a A M : ℝ), 0 < a ∧ 0 < M ∧
      ∀ b : Band, ∀ j ≥ J, (2:ℝ)^j * m b ≤ D →
        ε ≤ Charge.gap (XY.freeState b) (2^j) → ∀ᶠ N in atTop,
          g b j ^ 2 ≤ M * mean (in_band b.property).1.le j (meeting (N := N) T a A j) := by
  obtain ⟨V,k,_,hk,ha,hA,hC,hb,hf,hn,hm⟩ := parameter c K 0 (L+8) (by omega) hε
  have hp := coefficient_pos hε
  refine ⟨V.C,V.L,V.a,V.A,(coefficient ε)⁻¹,ha,inv_pos.mpr hp,?_⟩
  intro b j ht hw hg
  obtain ⟨i,hi⟩ : ∃ i, j = i+k := ⟨j-k,by omega⟩
  subst j
  have hh := retained b hd hc hL hK hroot le_rfl hA hC hb hε hf hn (hm i) hw hg
  filter_upwards [hh] with N hN
  exact (le_inv_mul_iff₀ hp).mpr
    (hN.trans (mean_le _ _ ⟨1,meeting_one V _⟩ (crossing_le V _)))

private theorem count {β W U a A : ℝ} {N i j t : ℕ} (hb : 0 < β)
    (hU : 0 < U) (hW : 0 ≤ W) {Z : Finset Site}
    (hZ : (Z.card : ℝ) ≤ U * ((2:ℝ)^j/2^i)^3)
    (hm : g β j ^ 2 ≤ U * ∑ z ∈ Z, meanHit hb.le a A N t j z ^ 2)
    (hr : ∀ z, ∀ e ∈ ends a A j z, hit hb.le N t z e ^ 2 * g β i ≤
      U * hit hb.le N (11*t) z e * splitPair β t z e)
    (ho : ∀ z, ∀ e ∈ ends a A j z, hit hb.le N (11*t) z e * g β i ≤ U * g β j ^ 2)
    (hs : ∀ z, ∀ e ∈ ends a A j z, splitPair β t z e * relative β i ≤ W) :
    g β i ^ 2 * relative β i ≤ U^4 * ((2:ℝ)^j/2^i)^3 * W := by
  have hu : 0 < g β i := free_axial_pos hb _
  have hv : 0 < g β j := free_axial_pos hb _
  have hd := relative_pos hb i
  let F (z : Site) := meanHit hb.le a A N t j z
  have hf (z : Site) : F z ^ 2 * (g β i ^ 2 * relative β i) ≤ U^2 * g β j ^ 2 * W :=
    meanHit_bound hb.le (by positivity) (by positivity) fun e hz =>
      CommonHit.single hu.le hd.le (splitPair_nonneg hb.le) hU.le (hr z e hz) (ho z e hz)
        (hs z e hz)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  calc
    _ ≤ (U * ∑ z ∈ Z, F z^2) * (g β i ^ 2 * relative β i) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = U * ∑ z ∈ Z, F z ^ 2 * (g β i ^ 2 * relative β i) := by
      rw [mul_assoc,Finset.sum_mul]
    _ ≤ U * (Z.card • (U^2 * g β j ^ 2 * W)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun z _ => hf z) hU.le
    _ ≤ U * ((U * ((2 : ℝ)^j / 2^i)^3) * (U^2 * g β j ^ 2 * W)) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ (by positivity)) hU.le
    _ = _ := by ring

private theorem prices (hd : Density D c) (hc : 0 < c) (hL : 4 ≤ L)
    (hK : 0 ≤ K) (hroot : Roots D K L) {B : ℕ} (hB : L+8 ≤ B)
    {a : ℝ} (ha : 0 < a) (M A : ℝ) :
    ∃ (p : ℕ) (W : ℝ), 1 ≤ a*2^p ∧ M ≤ W ∧ ∀ (b : Band) (i j : ℕ),
      i+p ≤ j → (2:ℝ)^j * m b ≤ D → ∀ᶠ N in atTop,
      (∀ z, ∀ e ∈ ends a A j z, hit (in_band b.property).1.le N (B*2^i) z e ^ 2 * g b i ≤
        W * hit (in_band b.property).1.le N (11*(B*2^i)) z e * splitPair b (B*2^i) z e) ∧
      (∀ z, ∀ e ∈ ends a A j z,
        hit (in_band b.property).1.le N (11*(B*2^i)) z e * g b i ≤ W * g b j ^ 2) := by
  have hB' : 1 ≤ B := by omega
  obtain ⟨d,hd',hi⟩ := hd.interior_at hc hB'
  obtain ⟨p,hq⟩ := pow_unbounded_of_one_lt
    ((1 + 33 * (↑(4*B : ℕ) : ℝ)) / a) (show (1:ℝ) < 2 by norm_num)
  have hp := (div_le_iff₀' ha).mp hq.le
  have hp' : 1 + 33 * (B:ℝ) ≤ a*2^p := by
    refine le_trans ?_ hp
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) B]
  let R := Linear.price K (11*B)^2
  let U := max R (max (4 * slidingConstant / c) (16 * (4 * slidingConstant / c)^2 / d))
  let V := R * (pointDecayConstant * ((2:ℝ)^p)^3 / c)^2
  let W := max M (max (2*U^3) V)
  have hR : 2*U^3 ≤ W := le_trans (le_max_left ..) (le_max_right ..)
  have hO : V ≤ W := le_trans (le_max_right ..) (le_max_right ..)
  have hU : 4 * slidingConstant / c ≤ U := le_trans (le_max_left ..) (le_max_right ..)
  have hU' : 16 * (4 * slidingConstant / c)^2 / d ≤ U :=
    le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨p,W,le_trans (le_add_of_nonneg_right (by positivity)) hp',le_max_left ..,?_⟩
  intro b i j hij hm
  obtain ⟨s,hs,hs',hj,hz⟩ := Arrival.separation hp' hij
  have ht := Linear.tests (A := A) hK hL hB hroot hi (le_refl R) hp b b.property i j hij hm
  have hr := Arrival.relay_bound b.property hd hc hd' (le_max_left R _) hU hU' hm
    (show i ≤ j by omega) (Nat.le_mul_of_pos_left (2^i) hB') hs hz ht
  have ho := Arrival.outer_bound b.property hd hc (sq_nonneg _) (by positivity) hm hs hs' hj hz ht
  filter_upwards [hr,ho] with N h₁ h₂
  exact ⟨fun z e he => (h₁ z e he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR (hit_nonneg _)) (splitPair_nonneg (in_band b.property).1.le)),
    fun z e he => (h₂ z e he).trans (mul_le_mul_of_nonneg_right hO (sq_nonneg _))⟩

/-- A fixed positive deficit only at the outer endpoint suffices.
The inner endpoint needs the charge history, while the outer one is
measured by the full charge envelope. -/
theorem pair (hd : Density D c) (hc : 0 < c) (hL : 4 ≤ L)
    (hK : 0 ≤ K) (hroot : Roots D K L) (hε : 0 < ε) (hC : 1 ≤ C)
    (hsplit : Split.AtRecord D ρ) :
    ∃ (J : ℕ) (U : ℝ), 0 < U ∧ ∀ (b : Band) (i j : ℕ),
      i+J ≤ j → (2:ℝ)^j * m b ≤ D → ε ≤ Charge.gap (XY.freeState b) (2^j) →
      Charge.Regular (Qualification.amplitude (XY.freeState b)) (-ρ) C (2^i) →
      g b i ^ 2 * relative b i ≤ U * ((2:ℝ)^j/2^i)^3 *
        (g b j * NearLeg.width (XY.freeState b) ρ j) := by
  obtain ⟨T,J,a,A,M,ha,hM,hm⟩ := contact hd hc hL hK hroot hε
  obtain ⟨B,⟨q,R,hR,hs⟩,hB⟩ := ((hsplit C hC a A ha).and_eventually
    (eventually_ge_atTop (L+8))).exists
  let F := max M ((3*((T:ℝ)+1))^3)
  obtain ⟨p,W,hp,hF,hp'⟩ := prices hd hc hL hK hroot hB ha F A
  have h₁ : M ≤ W := (le_max_left ..).trans hF
  have h₂ : (3*((T:ℝ)+1))^3 ≤ W := (le_max_right ..).trans hF
  have hW := hM.trans_le h₁
  refine ⟨max J (max p q),W^4*R,by positivity,?_⟩
  intro b i j hij hw hg hr
  obtain ⟨N,hd',hrelay,hout⟩ := ((hm b j (by omega) hw hg).and
    (hp' b i j (by omega) hw)).exists
  have hβ := (in_band b.property).1
  have hi : (2:ℝ)^i ≤ a*2^j := by
    calc
      _ ≤ (a*2^p)*2^i := le_mul_of_one_le_left (by positivity) hp
      _ = a*2^(i+p) := by rw [add_comm,pow_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) ha.le
  obtain ⟨Z,hZ,hm'⟩ := detect_one (B := B) hβ.le (by omega) (by omega) hi h₂
    (hd'.trans (mul_le_mul_of_nonneg_right h₁ (mean_nonneg ..)))
  have hw' := Ratio.Window.width_pos (Return.Active.band b) ρ j
  have hgj : 0 < g b j := free_axial_pos hβ _
  exact (count hβ hW (by positivity : 0 ≤ R*g b j*NearLeg.width (XY.freeState b) ρ j)
    hZ hm' hrelay hout (hs b b.property i j (by omega) hw hr)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Meeting
