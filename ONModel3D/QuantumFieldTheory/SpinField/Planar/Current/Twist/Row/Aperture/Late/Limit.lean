module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Limit

/-! Keep the excursion height fixed, choose the grid, and only then
shrink the neighborhood of the previously visited sites. The argument
takes place on the finite free graph throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open Chosen (graph ends mark Law)
open scoped ENNReal Classical

open Scaling.Record.Axis (volumeWeight)
open Contact (clock)
variable {ν : Law} {p A M H K ε : ℝ} {B : ℕ} {u : ℕ → ℕ}

private theorem shrink (a : ℝ) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ j : ℕ, l ≤ j → a * 2^(j-l) < b * 2^(j-m) := by
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (a/b) one_lt_two
  have ha := (div_lt_iff₀' hb).mp he
  filter_upwards [eventually_ge_atTop (m+e)] with l hl j hj
  refine (mul_lt_mul_of_pos_right ha (by positivity : (0:ℝ)<2^(j-l))).trans_le ?_
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) hb.le

theorem of_excursion (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (hB : 10 ≤ B) (hK : 0 < K) (ht : Contact.TimeBound ν B K)
    (V : Annulus) (hm : 20 ≤ V.a * 2^V.L)
    (hH : 0 < H) (hf : Contact.Flat ν u H) (hc : Contact.Concentrated ν u)
    (hx : ∀ (m : ℕ) {h η : ℝ}, 0 < h → 0 < η → ∀ᶠ k : ℕ in atTop,
      ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      Excursion.mass ν V N (u n) (2*(2:ℝ)^(u n-k)) (h*2^(u n-m)) ≤
        ENNReal.ofReal (η * clock ν (u n) * clock ν (u n-k))) :
    Contact.Late ν V u := by
  obtain ⟨D,hD,L,hl⟩ := incident_bound hν hp hA hg hB hK ht hm
  intro m a h ε ha hh he
  obtain ⟨c,η,hc',hη,hs⟩ := parameters he hD
  obtain ⟨k,hk,hx'⟩ := ((eventually_ge_atTop L).and (hx m hh hη)).exists
  obtain ⟨t,ht'⟩ := (initial_scaled hν hp hA hg hM hw hB hK ht V hH hf hc k hη).exists
  filter_upwards [shrink a one_pos t,shrink a hh m] with l h₁ h₂
  filter_upwards [hx',ht',hc.increasing.tendsto_atTop.eventually
    (eventually_ge_atTop (max l k))] with n hn hn' hu
  have hi : u n-k + L ≤ u n := by omega
  filter_upwards [hn,hn',hl _ _ hi,eventually_ge_atTop ((V.C+2)*2^(u n))] with N hN hN' hN'' hR
  have hr := h₁ (u n) (by omega)
  rw [one_mul] at hr
  exact estimate hν hc' hη hD he hs (Nat.sub_le _ _) hR (by positivity)
    hr.le (h₂ (u n) (by omega)) hN'' hN' hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
