module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Family.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Contact
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! The high part of a single test of bounded support is not seen by distant
families, linearly in the size of the test. In particular coincident inputs
are allowed in a cluster of bounded size. -/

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

open Product (indices groupedSeries representative joint)

theorem slot_small (h : Available s) (O : Fin p → Family a M) {K : ℝ} (e A : ℕ) (L : Dual ℝ B) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ k j : ℕ, 2 ≤ j ∧ ∃ C ≥ (0:ℝ), ∀ (n n' : ℕ),
      n = n'+e → ∀ X : Fin (p+1) → Site, (∀ i, ‖X i‖ ≤ K*b^n') →
      (∀ i j, i ≠ j → b^n' ≤ ‖X i-X j‖) → ∀ x : Test,
      |L (joint a M (Fin.cons (V.high x) (batch O n) : Fin (p+1) → Test) X)| ≤
        C*((b^A)⁻¹)^n'*amount v M k j (representative a M x) := by
  have hb := base_one v
  have hb₀ := zero_lt_one.trans hb
  let G := clusterGrowth O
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
  let γ : Fin (p+1) → ℝ := Fin.cons T fun i => (O i).energy
  have hγ (i) : γ i ≤ T := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact le_rfl
    · exact hET i
  obtain ⟨N₂,l₂,j₂,hj₂,H,hH,h₂⟩ := Product.separated a M V h.1 hγ L K
  obtain ⟨C₁,hC₁,h₁⟩ := low_amount a M V h.1 l₂ hj₂
  obtain ⟨k₈,p₈,hp₈,C₈,hC₈,h₈⟩ := lowSize_shift a M V
  choose C₁₂ hC₁₂ h₁₂ using fun i => input_growth (O i) l₂ hj₂
  obtain ⟨F,hF,hF',_⟩ := forced_sum (inv_nonneg.mpr hb₀.le) zero_lt_one
    (by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hb) N₂
  have hP₁₂ : 0 ≤ ∏ i, C₁₂ i := prod_nonneg fun i _ => hC₁₂ i
  let k := max l₂ k₈
  let j := max j₂ p₈
  have hj : 2 ≤ j := hj₂.trans (le_max_left ..)
  refine ⟨k,j,hj,H*F*((1+C₁*C₈)*∏ i, C₁₂ i)*(b^G)^e,by positivity,?_⟩
  intro n n' hn X hX hX' x
  let f : Fin (p+1) → Test := Fin.cons (V.high x) (batch O n)
  let g (i) := representative a M (f i)
  let Y := amount v M k j (representative a M x)
  have hY : 0 ≤ Y := amount_nonneg ..
  have hlow : lowSize a M V x ≤ C₈*Y := by
    have hz : (0:Site) ∈ box (radius m 0) := by rw [mem_box_norm,norm_zero]; positivity
    have h' := h₈ 0 x 0 hz
    have hz' : linear (S 0) x = x := by
      rw [Meet.Restart.Layer.shiftMap_zero]
      exact Series.ext fun _ => rfl
    rw [pow_zero,one_apply_eq_self,hz',one_apply_eq_self] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (amount_mono hp₈ (le_max_right ..) (le_max_right ..) _) hC₈)
  have hx : amount v M l₂ j₂ (g 0) ≤ (1+C₁*C₈)*Y := by
    change amount v M l₂ j₂ (representative a M (V.high x)) ≤ _
    rw [V.high_apply,Product.representative_sub]
    refine (Product.amount_sub v M l₂ hj₂ _ _).trans ?_
    rw [add_mul,one_mul,mul_assoc C₁]
    exact add_le_add (amount_mono hj₂ (le_max_left ..) (le_max_left ..) _)
      ((h₁ x).trans (mul_le_mul_of_nonneg_left hlow hC₁))
  have ho : ∏ i : Fin p, amount v M l₂ j₂ (g i.succ) ≤ (∏ i, C₁₂ i)*(b^G)^n := by
    rw [← growth_prod O n,← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => amount_nonneg ..) fun i _ => h₁₂ i n
  have habove (i) : V.Above a M (γ i) (g i) := by
    apply above_rep
    refine Fin.cases ?_ (fun i => ?_) i
    · exact V.above_high a M T x
    · exact batch_above V O n i
  have he : joint a M f X = joint a M g X := (Product.group_agrees a M _ fun i =>
    (Product.representative_agrees a M (f i)).symm.map (linear (S (X i)))).scalar (reading s.dynamics.Q)
  have hs := h₂ n' X g hX hX' habove
  have hsum : ∑ i, γ i = T+∑ i, (O i).energy := Fin.sum_univ_succ γ
  have hprod : ∏ i, amount v M l₂ j₂ (g i) ≤ (1+C₁*C₈)*(∏ i, C₁₂ i)*(b^G)^n*Y := by
    rw [Fin.prod_univ_succ]
    exact (mul_le_mul hx ho (prod_nonneg fun _ _ => amount_nonneg ..) (by positivity)).trans_eq (by ring)
  have hrate : pathRate m (∑ i, γ i) N₂ n'*(b^G)^n' ≤ F*((b^A)⁻¹)^n' := by
    have hq := hF' n'
    rw [mul_one] at hq
    have he' : b^(-∑ i, γ i)*b^G ≤ b⁻¹*(b^A)⁻¹ := by
      rw [← Real.rpow_natCast b G,← Real.rpow_add hb₀,← Real.rpow_natCast b A,
        ← Real.rpow_neg_one,← Real.rpow_neg hb₀.le,← Real.rpow_add hb₀]
      refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
      rw [hsum]
      linarith only [hT,hE']
    calc
      _ = (n'+1:ℝ)^N₂*(b^(-∑ i, γ i)*b^G)^n' := by rw [pathRate,mul_pow]; ring
      _ ≤ (n'+1:ℝ)^N₂*(b⁻¹*(b^A)⁻¹)^n' := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) he' _) (by positivity)
      _ = ((n'+1:ℝ)^N₂*b⁻¹^n')*((b^A)⁻¹)^n' := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (by positivity)
  change |L (joint a M f X)| ≤ _
  rw [he]
  refine hs.trans ((mul_le_mul_of_nonneg_left hprod (mul_nonneg hH (pathRate_nonneg ..))).trans ?_)
  rw [hn,pow_add (b^G)]
  calc
    _ = H*((1+C₁*C₈)*∏ i, C₁₂ i)*(b^G)^e*(pathRate m (∑ i, γ i) N₂ n'*(b^G)^n')*Y := by ring
    _ ≤ H*((1+C₁*C₈)*∏ i, C₁₂ i)*(b^G)^e*(F*((b^A)⁻¹)^n')*Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate (by positivity)) hY
    _ = _ := by ring

theorem contact_small (h : Available s) (O : Fin p → Family a M) (P : Fin q → Family a M)
    {K : ℝ} (e A : ℕ) (L : Dual ℝ B) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ C ≥ (0:ℝ), ∀ (n n' : ℕ), n = n'+e →
      ∀ (X : Fin (p+1) → Site) (w : Fin q → Site),
      (∀ i, ‖X i‖ ≤ K*b^n') → (∀ i j, i ≠ j → b^n' ≤ ‖X i-X j‖) → (∀ i, ‖w i‖ ≤ K) →
      |L (joint a M (Fin.cons (V.high (groupedSeries s (indices q) (batch P n) w)) (batch O n) :
          Fin (p+1) → Test) X)| ≤ C*((b^A)⁻¹)^n' := by
  have hb := base_one v
  have hb₀ := zero_lt_one.trans hb
  let G := clusterGrowth P
  obtain ⟨T₀,h₀⟩ := slot_small a M h O (K := K) e (A+G) L
  refine ⟨T₀,fun T hT V => ?_⟩
  obtain ⟨k,j,hj,C₁,hC₁,h₁⟩ := h₀ T hT V
  obtain ⟨l₂,j₂,hj₂,C₂,hC₂,h₂⟩ := rep_amount a M V h.1 k hj
  obtain ⟨l₃,j₃,hj₃,C₃,hC₃,h₃⟩ := Product.joint_amount (M := M) s q K 0 l₂ hj₂
  choose C₄ hC₄ h₄ using fun i => input_growth (P i) l₃ hj₃
  have hP₄ : 0 ≤ ∏ i, C₄ i := prod_nonneg fun i _ => hC₄ i
  refine ⟨C₁*(C₂*(C₃*∏ i, C₄ i))*(b^G)^e,by positivity,fun n n' hn X w hX hX' hw => ?_⟩
  let x := groupedSeries s (indices q) (batch P n) w
  let y := groupedSeries s (indices q) (fun i => representative a M (batch P n i)) w
  have hxy : representative a M x = representative a M y := Product.representative_congr a M
    (Product.group_agrees a M _ fun i => (Product.representative_agrees a M _).symm.map (linear (S (w i))))
  have hy : Product.Placed m K 0 w :=
    ⟨fun i => by simpa only [pow_zero,mul_one] using hw i,fun h₀ => (Nat.lt_irrefl 0 h₀).elim⟩
  have hp : ∏ i, amount v M l₃ j₃ (representative a M (batch P n i)) ≤ (∏ i, C₄ i)*(b^G)^n := by
    rw [← growth_prod P n,← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => amount_nonneg ..) fun i _ => h₄ i n
  have hx : amount v M k j (representative a M x) ≤ C₂*(C₃*((∏ i, C₄ i)*(b^G)^n)) := by
    rw [hxy]
    exact (h₂ _).trans (mul_le_mul_of_nonneg_left (((h₃ 0 w hy _).2 rfl).trans
      (mul_le_mul_of_nonneg_left hp hC₃)) hC₂)
  refine (h₁ n n' hn X hX hX' x).trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_)
  have hA : ((b^(A+G))⁻¹)^n'*(b^G)^n' = ((b^A)⁻¹)^n' := by
    rw [← mul_pow,pow_add,mul_inv,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  rw [hn,pow_add (b^G),← hA]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Family
end
