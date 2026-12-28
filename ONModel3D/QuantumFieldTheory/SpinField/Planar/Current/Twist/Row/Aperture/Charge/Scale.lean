module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Replay

/-! The clock in a dyadic window is the volume times the physical
charge amplitude. Retain an intact neighborhood up to the first
entrance. The linear root estimate controls the remaining bridge
on a smaller scale, while the two tagged positions are summed back
on the large graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Time

open NonGaussian NonGaussian.Bridge
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Arrival
open scoped ENNReal Classical
open Filter
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open StatisticalMechanics.PhaseDiagram
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Scaling.Thermal
open Scaling.Record.Contact (clock)
open Qualification (amplitude)
open Newton.Contact (Roots)

local notation "ν₀" => XY.freeState betaChi

abbrev graph (N : ℕ) := freeGraph betaChi_pos.le (box N)

abbrev hit (N : ℕ) (q : ↥(box N) → ℝ) (z : Site) (t : ℕ) (a b : ↥(box N)) :=
  (visit (graph N) q a b (cube z t)).toReal

abbrev pay (N : ℕ) (q : ↥(box N) → ℝ) (z : Site) (t : ℕ) (a b : ↥(box N)) :=
  Label.diagonal (graph N) q (box t) (place N z) a b

variable {N i j l L t R : ℕ} {a b : ↥(box N)} {z : Site} {q : ↥(box N) → ℝ}
  {K U k e c F ρ α H : ℝ}

theorem clear_small (h : Linear.Clear q z R) (ht : t ≤ R) : Linear.Clear q z t :=
  ⟨h.nonneg,h.upper,fun x hx => h.room x (box_subset ht hx),
    fun x hx => h.intact x (box_subset ht hx)⟩

theorem step_out (hr : t+1 ≤ R) (hx : ¬ cube z R a) (he : ‖a.val-b.val‖ = 1) :
    ¬ cube z t b := by
  intro h
  apply hx
  rw [cube,mem_box_norm]
  refine (Linear.triangle a.val b.val z).trans ?_
  rw [he]
  exact (add_le_add le_rfl (mem_box_norm.mp h)).trans (by
    exact_mod_cast (show 1+t ≤ R by omega))

theorem place_inside (hq : Linear.Clear q z R) (ht : t ≤ R) (x : Site) (hx : x ∈ box t) :
    cube z R (place N z x) := by
  have he := box_subset ht hx
  rw [cube,place_eq hq.room x he,add_sub_cancel_left]
  exact he

theorem after_entry (hq : Linear.Clear q z R)
    {r : ↥(box N) → ℝ} (he : Entered (graph N) q (cube z R) a r) :
    Linear.Clear r z R :=
  ⟨he.nonnegative,he.decrease.trans hq.upper,hq.room,
    fun _ hx => (he.intact _ hx).trans (hq.intact _ hx)⟩

/-- The comparison before covering and absorbing the larger hit. -/
def Square (N L i : ℕ) (C : ℝ) : Prop :=
  ∀ q z, Linear.Clear (N := N) q z (L * 2^i) → ∀ a b,
    ¬cube z (L*2^i) a → ¬cube z (L*2^i) b →
      hit N q z (2^i) a b ^ 2 * clock ν₀ i ≤
        C * hit N q z (L * 2^i) a b * pay N q z (3*2^i) a b

theorem critical_band : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩

theorem previous (he : 0 < e) (hc : 0 < c)
    (hd : c * Threshold.boxDensity ν₀ (2^j) ≤ g betaChi j) (hij : i ≤ j) :
    e * Weak.level betaChi (2^j)^2 ≤ (e/c) * g betaChi i := by
  have hm : g betaChi j ≤ g betaChi i :=
    (free_regular critical_band).axial_antitone (Nat.pow_le_pow_right (by decide) hij)
  rw [Weak.level_sq critical_band]
  have hs := mul_le_mul_of_nonneg_left (hd.trans hm) (div_pos he hc).le
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at hs
  exact hs

theorem product_test (hl : 4 ≤ l) (hK : 0 ≤ K)
    (hr : Linear.Root betaChi_pos.le K N l i)
    {B : ℕ} (hB : l+8 ≤ B) (hij : 2^j = B*2^i)
    (hL : 12 ≤ L) (hq : Linear.Clear q z (L*2^j))
    (hb : ¬cube z (L*2^j) b) (he : 0 < e) (hc : 0 < c)
    (hd : c * Threshold.boxDensity ν₀ (2^j) ≤ g betaChi j)
    (hU : e/c * Linear.price K B ^ 2 ≤ U)
    {r : ↥(box N) → ℝ} (ha : Entered (graph N) q (cube z (L*2^j)) a r) :
    hit N r z (2^j) a b * (e * Weak.level betaChi (2^j)^2) ≤
      U * product (graph N) r a b (box (3*2^j)) (place N z) := by
  have h₁ := Nat.mul_le_mul_right (2^j) hL
  have h₂ : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have h₃ : 10*2^j+1 ≤ L*2^j := by omega
  obtain ⟨w,hw,hwa⟩ := ha.adjacent
  have ht := hr.product_bound critical_band hK hl (show 1 ≤ B by omega)
    ((Nat.mul_le_mul_right _ hB).trans_eq hij.symm) hij.le
    (clear_small (after_entry hq ha) (by omega)) (step_out h₃ hw (Linear.step_norm hwa))
    (show ¬cube z (10*2^j) b from fun h => hb (box_subset (by omega) h))
  have hs : i ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < B)).trans_eq hij.symm)
  refine (mul_le_mul_of_nonneg_left (previous he hc hd hs) ENNReal.toReal_nonneg).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ht (div_pos he hc).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hU (product_nonneg ..)

theorem square_of_local (hl : 4 ≤ l) (hK : 0 ≤ K)
    (hr : Linear.Root betaChi_pos.le K N l i)
    {B : ℕ} (hB : l+8 ≤ B) (hij : 2^j = B*2^i)
    (hL : 12 ≤ L) (he : 0 < e) (hc : 0 < c)
    (hd : c * Threshold.boxDensity ν₀ (2^j) ≤ g betaChi j)
    (hU : e/c * Linear.price K B ^ 2 ≤ U)
    (hk : k ≤ U) (hk' : 16*k^2 ≤ U)
    (hw : ∀ (q : ↥(box N) → ℝ) (z : Site), Linear.Clear q z (L*2^j) →
      Label.Diagonal.Local (graph N) q (box (3*2^j)) (place N z)
        (Jump.tile (2*2^j) 0) k (e * Weak.level betaChi (2^j)^2) (amplitude ν₀ (2^j))) :
    Square N L j (2*U^3*Label.Diagonal.cost k) := by
  intro q z hq a b ha hb
  have h₁ := Nat.mul_le_mul_right (2^j) hL
  have hs := local_rejoin (hw q z hq) hq.nonneg (by positivity)
    (Jump.tile_size (one_le_pow₀ one_le_two : 1 ≤ (2:ℕ)^j)).1 ha
    (B := cube z (2^j)) (fun _ h => box_subset (by omega) h)
    (place_inside hq (by omega : 3*2^j ≤ L*2^j))
    hk hk' (fun _ r h => hw r z (after_entry hq h))
    (fun _ _ h => product_test hl hK hr hB hij hL hq hb he hc hd hU h)
  simpa only [clock,Nat.cast_pow,Nat.cast_two] using hs

theorem squares (hl : 4 ≤ l) (hK : 0 ≤ K) (hr : Roots 0 K l)
    (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j, Charge.Regular (X betaChi) (1+α) H (2^j)) :
    ∃ L : ℕ, 12 ≤ L ∧ ∃ C > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ᶠ N in atTop, Square N L j C := by
  let ρ := 3-α/2
  obtain ⟨F,hF,hf⟩ := Aperture.Record.regular hα hα' hH hu
    (by unfold ρ; linarith only [hα] : 3-α < ρ) (by unfold ρ; linarith only [hα])
  obtain ⟨e,he,k,hk,L,hL,hw⟩ := Label.Diagonal.uniform
    (by unfold ρ; linarith only [hα'] : 0 ≤ ρ) (by unfold ρ; linarith only [hα]) hF
  obtain ⟨c,hc,hd⟩ := Marked.Transfer.density hα (zero_lt_one.trans_le hH)
  let d := l + 8
  have hB : l+8 ≤ 2^d := d.lt_two_pow_self.le
  let U := max (e/c * Linear.price K (2^d)^2) (max k (16*k^2))
  have hkU : k ≤ U := (le_max_left ..).trans (le_max_right ..)
  have hU := (zero_lt_one.trans_le hk).trans_le hkU
  refine ⟨L,hL,2 * U^3 * Label.Diagonal.cost k,
    mul_pos (by positivity) (Label.Diagonal.cost_pos hk),?_⟩
  filter_upwards [eventually_ge_atTop d] with j hj
  have hb : betaChi ∈ Set.Icc (betaChi / 2) betaChi := ⟨half_le_self betaChi_pos.le,le_rfl⟩
  filter_upwards [hr betaChi hb (j-d) (by rw [m_betaChi,mul_zero])] with N hN
  refine square_of_local hl hK hN hB (by rw [← pow_add,Nat.add_sub_of_le hj]) hL he hc
    (hd Label.critical j (hu j)).1 (le_max_left ..) hkU
    ((le_max_right ..).trans (le_max_right ..)) ?_
  intro q z hq
  have ht : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  exact (hw k le_rfl L le_rfl).1 Label.critical _ ht (hf j) N z 0 q
    (by simpa only [add_zero] using hq) (box (3*2^j))
    (fun x hx => Jump.mem_tile.mpr (by rwa [sub_zero])) (Jump.tile_size ht).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Time
end
