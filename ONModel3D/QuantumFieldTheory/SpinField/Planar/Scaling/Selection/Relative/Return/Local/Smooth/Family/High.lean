module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Family.Descent
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Step

/-! The high part of a cluster of families does not see distant families up to any
prescribed power of the ratio of the scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Family

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {k p q : ℕ}

open Product (indices groupedSeries representative stage joint)

theorem high_small (h : Available s) (O : Fin p → Family a M) (P : Fin q → Family a M)
    {K : ℝ} (hK : 0 ≤ K) (e A : ℕ) (L : Dual ℝ B) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ (n l n' : ℕ),
      l+N ≤ n' → l ≤ n → n ≤ n'+e → ∀ (X : Fin (p+1) → Site) (w : Fin q → Site),
      (∀ i, ‖X i‖ ≤ K*b^n') → (∀ i j, i ≠ j → b^n' ≤ ‖X i-X j‖) →
      (∀ i, ‖w i‖ ≤ K*b^l) → (∀ i j, i ≠ j → b^l ≤ ‖w i-w j‖) →
      |L (joint a M (Fin.cons (V.high (groupedSeries s (indices q) (batch P n) w)) (batch O n) :
          Fin (p+1) → Test) X)| ≤ C*((b^A)⁻¹)^(n'-l) := by
  have hb := base_one v
  have hb₂ : (2:ℝ) ≤ b := v.wide.le
  have hb₀ := zero_lt_one.trans hb
  have hm : 1 ≤ m := by
    have h₂ : 2 < width m := by exact_mod_cast v.wide
    unfold width at h₂
    omega
  let G := clusterGrowth P+3+clusterGrowth O
  let E := ∑ i, |(O i).energy|
  have hE (i) : (O i).energy ≤ E := (le_abs_self _).trans
    (single_le_sum (f := fun i => |(O i).energy|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have hE' : -E ≤ ∑ i, (O i).energy := by
    rw [neg_le,← sum_neg_distrib]
    exact sum_le_sum fun i _ => neg_le_abs _
  refine ⟨G+A+1+E,fun T hT V => ?_⟩
  have hET (i) : (O i).energy ≤ T := (hE i).trans (by
    have : (0:ℝ) ≤ (G:ℝ)+A+1 := by positivity
    linarith only [hT,this])
  let D := 2*(p+1+q)+2
  obtain ⟨C₁,hC₁,N₁,h₁⟩ := descent a M h V O P hK D e A L
  let γ : Fin (p+1) → ℝ := Fin.cons T fun i => (O i).energy
  have hγ (i) : γ i ≤ T := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact le_rfl
    · exact hET i
  obtain ⟨N₂,l₂,j₂,hj₂,H,hH,h₂⟩ := Product.separated a M V h.1 hγ L ((K+2)*b)
  obtain ⟨C₃,hC₃,h₃⟩ := cluster_high a M h V P K D l₂ hj₂
  choose C₄ hC₄ h₄ using fun i => (O i).grows D l₂ hj₂
  obtain ⟨F,hF,hF',_⟩ := forced_sum (inv_nonneg.mpr hb₀.le) zero_lt_one
    (by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hb) N₂
  have hP₄ : 0 ≤ ∏ i, C₄ i := prod_nonneg fun i _ => hC₄ i
  refine ⟨C₁+H*F*(C₃*∏ i, C₄ i)*(b^G)^(e+1)*b^A,by positivity,N₁+1,?_⟩
  intro n l n' hl hln hn X w hX hX' hw hw'
  obtain ⟨c,hc,hc'⟩ := Band.Path.common hm n' (Fin.append X fun j => X 0+w j)
  have hr (i) : Band.Path.Ready m D (X i+c) n' := by
    simpa only [Fin.append_left] using hc' (Fin.castAdd q i)
  have hrw (i) : Band.Path.Ready m D (w i+(X 0+c)) l := by
    have hi := hc' (Fin.natAdd (p+1) i)
    rw [Fin.append_right] at hi
    rw [← add_assoc,add_comm (w i)]
    exact ready_mono (by omega) hi
  have hr₀ : Band.Path.Ready m D (X 0+c) l := ready_mono (by omega) (hr 0)
  let x := groupedSeries s (indices q) (batch P n) w
  let f : Fin (p+1) → Test := Fin.cons (V.high x) (batch O n)
  let g (i) := representative a M (Band.Path.walk s (X i+c) l (f i))
  let y := Band.Path.placed m c l X
  let k := n'-l-1
  have hk : n'-l = k+1 := by dsimp only [k]; omega
  have hd := h₁ n l n' (by omega) hln hn X w c hc hX hX' hw hw' hr hrw
  have he : stage a M (indices (p+1)) f X c l = joint a M g y := Product.stage_eq a M _ f X c l
  have hrad (i) : ‖y i‖ ≤ (K+2)*b*b^k := by
    refine (Band.Path.placed_norm_le hc hX (by omega) i).trans_eq ?_
    rw [hk,pow_succ]
    ring
  have hgap (i j) (hij : i ≠ j) : b^k ≤ ‖y i-y j‖ := by
    refine le_trans ?_ (Band.Path.placed_sep hm (by omega) (hX' i j hij))
    rw [hk,pow_succ]
    have : 0 ≤ b^k := by positivity
    nlinarith
  have habove (i) : V.Above a M (γ i) (g i) := by
    apply above_rep
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (V.above_high a M T x).walk _ _
    · exact (batch_above V O n i).walk _ _
  have hs := h₂ k y g hrad hgap habove
  have hsum : ∑ i, γ i = T+∑ i, (O i).energy := Fin.sum_univ_succ γ
  have hprod : ∏ i, amount v M l₂ j₂ (g i) ≤ C₃*(∏ i, C₄ i)*(b^G)^(n-l) := by
    rw [Fin.prod_univ_succ]
    have hz : amount v M l₂ j₂ (g 0) ≤ C₃*(b^(clusterGrowth P+3))^(n-l) :=
      (h₃ (X 0+c) w n l (by omega) hw hw' hrw hr₀).1
    have ho : ∏ i : Fin p, amount v M l₂ j₂ (g i.succ) ≤ (∏ i, C₄ i)*(b^clusterGrowth O)^(n-l) := by
      rw [← growth_prod O (n-l),← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => amount_nonneg ..) fun i _ =>
        h₄ i _ n l (by omega) (ready_mono (by omega) (hr i.succ))
    refine (mul_le_mul hz ho (prod_nonneg fun _ _ => amount_nonneg ..) (by positivity)).trans_eq ?_
    dsimp only [G]
    rw [pow_add b (clusterGrowth P+3),mul_pow]
    ring
  have hrate : pathRate m (∑ i, γ i) N₂ k*(b^G)^k ≤ F*((b^A)⁻¹)^k := by
    have hq := hF' k
    rw [mul_one] at hq
    have he' : b^(-∑ i, γ i)*b^G ≤ b⁻¹*(b^A)⁻¹ := by
      rw [← Real.rpow_natCast b G,← Real.rpow_add hb₀,← Real.rpow_natCast b A,
        ← Real.rpow_neg_one,← Real.rpow_neg hb₀.le,← Real.rpow_add hb₀]
      refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
      rw [hsum]
      linarith only [hT,hE']
    calc
      _ = (k+1:ℝ)^N₂*(b^(-∑ i, γ i)*b^G)^k := by rw [pathRate,mul_pow]; ring
      _ ≤ (k+1:ℝ)^N₂*(b⁻¹*(b^A)⁻¹)^k := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) he' _) (by positivity)
      _ = ((k+1:ℝ)^N₂*b⁻¹^k)*((b^A)⁻¹)^k := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (by positivity)
  have hlast : |L (stage a M (indices (p+1)) f X c l)| ≤
      H*F*(C₃*∏ i, C₄ i)*(b^G)^(e+1)*b^A*((b^A)⁻¹)^(n'-l) := by
    rw [he]
    refine hs.trans ((mul_le_mul_of_nonneg_left hprod (mul_nonneg hH (pathRate_nonneg ..))).trans ?_)
    have hn' : (b^G)^(n-l) ≤ (b^G)^(e+1)*(b^G)^k := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (one_le_pow₀ hb.le) (by omega)
    have hA : b^A*((b^A)⁻¹)^(n'-l) = ((b^A)⁻¹)^k := by
      rw [hk,pow_succ,mul_comm (((b^A)⁻¹)^k),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    rw [mul_assoc _ (b^A),hA]
    calc
      _ ≤ H*pathRate m (∑ i, γ i) N₂ k*(C₃*(∏ i, C₄ i)*((b^G)^(e+1)*(b^G)^k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn' (by positivity))
          (mul_nonneg hH (pathRate_nonneg ..))
      _ = H*(C₃*∏ i, C₄ i)*(b^G)^(e+1)*(pathRate m (∑ i, γ i) N₂ k*(b^G)^k) := by ring
      _ ≤ H*(C₃*∏ i, C₄ i)*(b^G)^(e+1)*(F*((b^A)⁻¹)^k) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
      _ = _ := by ring
  have hsub := abs_add_le (L (joint a M f X)-L (stage a M (indices (p+1)) f X c l))
    (L (stage a M (indices (p+1)) f X c l))
  rw [sub_add_cancel] at hsub
  exact (hsub.trans (add_le_add hd hlast)).trans_eq (add_mul ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Family
end
