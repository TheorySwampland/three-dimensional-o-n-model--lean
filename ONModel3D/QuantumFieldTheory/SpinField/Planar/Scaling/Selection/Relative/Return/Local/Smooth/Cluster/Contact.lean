module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Output.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! The low part of a cluster is a sum over the output coordinates of the
cluster, each multiplying the reading with one label in its place. The high
part is negligible, also when points of the cluster coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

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

variable {k p q : ℕ} {T : ℝ}

open Product (indices groupedSeries representative joint)
open LocalTest (blend_comm)

/-- The reading as a linear function of the test in the first slot. -/
def slotRead (s : Setup v r) (f : Fin p → Test) (X : Fin (p+1) → Site) : Test →ₗ[R] R :=
  ((reading s.dynamics.Q).comp
    (Pair.multiplySeries (groupedSeries s (indices p) f (X ∘ Fin.succ)))).comp (linear (S (X 0)))

theorem joint_slot (c : Test) (f : Fin p → Test) (X : Fin (p+1) → Site) :
    joint a M (Fin.cons c f : Fin (p+1) → Test) X = a.eval M (slotRead s f X c) := by
  rw [joint,Product.observation,indices_succ,Product.groupedSeries_cons,Product.grouped_map,blend_comm]
  rfl

theorem low_expansion (V : Spectrum s T) (n : ℕ) (x : Test) (f : Fin p → Test)
    (X : Fin (p+1) → Site) :
    joint a M (Fin.cons (V.low x) f : Fin (p+1) → Test) X =
      ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
        V.entry a M j (((posterior s)^n) x) *
          joint a M (Fin.cons ((columnLabel V e j).input n) f : Fin (p+1) → Test) X := by
  rw [joint_slot]
  refine ((low_agrees_input a M V n x).scalar (slotRead s f X)).trans ?_
  simp only [lowInput,map_sum,map_smul,smul_eq_mul,map_mul,joint_slot]
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  rw [(Product.exists_section a M).choose_spec]

theorem slot_split (V : Spectrum s T) (x : Test) (f : Fin p → Test) (X : Fin (p+1) → Site) :
    joint a M (Fin.cons x f : Fin (p+1) → Test) X =
      joint a M (Fin.cons (V.high x) f : Fin (p+1) → Test) X +
        joint a M (Fin.cons (V.low x) f : Fin (p+1) → Test) X := by
  rw [joint_slot,joint_slot,joint_slot,← map_add,← map_add,V.high_apply,sub_add_cancel]

/-- Coincident inputs are allowed once the cluster has bounded size. -/
theorem contact_small (h : Available s) (O : Fin p → Label s) (P : Fin q → Label s)
    {K : ℝ} (e A : ℕ) (L : Dual ℝ B) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ C ≥ (0:ℝ), ∀ (n n' : ℕ), n = n'+e →
      ∀ (X : Fin (p+1) → Site) (w : Fin q → Site),
      (∀ i, ‖X i‖ ≤ K*b^n') → (∀ i j, i ≠ j → b^n' ≤ ‖X i-X j‖) → (∀ i, ‖w i‖ ≤ K) →
      |L (joint a M (Fin.cons (V.high (groupedSeries s (indices q) (batch P n) w)) (batch O n) :
          Fin (p+1) → Test) X)| ≤ C*((b^A)⁻¹)^n' := by
  have hb := base_one v
  have hb₀ := zero_lt_one.trans hb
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
  let γ : Fin (p+1) → ℝ := Fin.cons T fun i => (O i).energy
  have hγ (i) : γ i ≤ T := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact le_rfl
    · exact hET i
  obtain ⟨N₂,l₂,j₂,hj₂,H,hH,h₂⟩ := Product.separated a M V h.1 hγ L K
  obtain ⟨l₃,j₃,hj₃,C₀,hC₀,h₀⟩ := rep_amount a M V h.1 l₂ hj₂
  obtain ⟨l₅,j₅,hj₅,C₅,hC₅,h₅⟩ := Product.joint_amount (M := M) s q K 0 l₃ hj₃
  choose C₆ hC₆ h₆ using fun i => input_growth M (P i) l₅ hj₅
  obtain ⟨C₇,hC₇,h₇⟩ := low_walk a M h V 1 l₂ hj₂
  obtain ⟨k₈,p₈,hp₈,C₈,hC₈,h₈⟩ := lowSize_shift a M V
  obtain ⟨l₉,j₉,hj₉,C₉,hC₉,h₉⟩ := rep_amount a M V h.1 k₈ hp₈
  obtain ⟨l₁₀,j₁₀,hj₁₀,C₁₀,hC₁₀,h₁₀⟩ := Product.joint_amount (M := M) s q K 0 l₉ hj₉
  choose C₁₁ hC₁₁ h₁₁ using fun i => input_growth M (P i) l₁₀ hj₁₀
  choose C₁₂ hC₁₂ h₁₂ using fun i => input_growth M (O i) l₃ hj₃
  obtain ⟨F,hF,hF',_⟩ := forced_sum (inv_nonneg.mpr hb₀.le) zero_lt_one
    (by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hb) N₂
  have hP₆ : 0 ≤ ∏ i, C₆ i := prod_nonneg fun i _ => hC₆ i
  have hP₁₁ : 0 ≤ ∏ i, C₁₁ i := prod_nonneg fun i _ => hC₁₁ i
  have hP₁₂ : 0 ≤ ∏ i, C₁₂ i := prod_nonneg fun i _ => hC₁₂ i
  let R₁ := C₀*(C₅*∏ i, C₆ i)+C₇*(C₈*(C₉*(C₁₀*∏ i, C₁₁ i)))
  have hR₁ : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  refine ⟨H*F*(R₁*(C₀^p*∏ i, C₁₂ i))*(b^G)^e,by positivity,?_⟩
  intro n n' hn X w hX hX' hw
  let x := groupedSeries s (indices q) (batch P n) w
  let f : Fin (p+1) → Test := Fin.cons (V.high x) (batch O n)
  let g (i) := representative a M (f i)
  have hy : Product.Placed m K 0 w :=
    ⟨fun i => by simpa only [pow_zero,mul_one] using hw i,fun h₀ => (Nat.lt_irrefl 0 h₀).elim⟩
  have hbatch {Z : Fin q → ℝ} {l j : ℕ} (hz : ∀ i n, amount v M l j ((P i).input n) ≤ Z i*(b^(P i).growth)^n) :
      ∏ i, amount v M l j (batch P n i) ≤ (∏ i, Z i)*(b^clusterGrowth P)^n := by
    rw [← growth_prod P n,← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => amount_nonneg ..) fun i _ => hz i n
  have hx₁ : amount v M l₂ j₂ (representative a M x) ≤ C₀*(C₅*∏ i, C₆ i)*(b^clusterGrowth P)^n := by
    refine (h₀ _).trans ((mul_le_mul_of_nonneg_left (((h₅ 0 w hy (batch P n)).2 rfl).trans
      (mul_le_mul_of_nonneg_left (hbatch h₆) hC₅)) hC₀).trans_eq (by ring))
  have hx₂ : lowSize a M V x ≤ C₈*(C₉*(C₁₀*∏ i, C₁₁ i))*(b^clusterGrowth P)^n := by
    have hz : (0:Site) ∈ box (radius m 0) := by rw [mem_box_norm,norm_zero]; positivity
    have h' := h₈ 0 x 0 hz
    have hz' : linear (S 0) x = x := by
      rw [Meet.Restart.Layer.shiftMap_zero]
      exact Series.ext fun _ => rfl
    rw [pow_zero,one_apply_eq_self,hz',one_apply_eq_self] at h'
    refine h'.trans ((mul_le_mul_of_nonneg_left ((h₉ _).trans (mul_le_mul_of_nonneg_left
      (((h₁₀ 0 w hy (batch P n)).2 rfl).trans (mul_le_mul_of_nonneg_left (hbatch h₁₁) hC₁₀)) hC₉))
      hC₈).trans_eq (by ring))
  have hx : amount v M l₂ j₂ (g 0) ≤ R₁*(b^(clusterGrowth P+3))^n := by
    change amount v M l₂ j₂ (representative a M (V.high x)) ≤ _
    rw [V.high_apply,Product.representative_sub]
    refine (Product.amount_sub v M l₂ hj₂ _ _).trans ?_
    have hready : Band.Path.Ready m 1 0 0 := fun start z hz hD => by omega
    have hlow := (h₇ 0 x n 0 0 le_rfl (Nat.zero_le n) hready).2 rfl
    rw [Band.Path.walk_zero,pow_zero,one_apply_eq_self,Nat.sub_zero] at hlow
    have h₃ : (b^clusterGrowth P)^n ≤ (b^(clusterGrowth P+3))^n :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb.le (Nat.le_add_right ..)) _
    dsimp only [R₁]
    rw [add_mul]
    refine add_le_add (hx₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))) (hlow.trans ?_)
    calc
      _ ≤ C₇*(C₈*(C₉*(C₁₀*∏ i, C₁₁ i))*(b^clusterGrowth P)^n)*(b^3)^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₂ hC₇) (by positivity)
      _ = _ := by rw [pow_add,mul_pow]; ring
  have ho : ∏ i : Fin p, amount v M l₂ j₂ (g i.succ) ≤ C₀^p*(∏ i, C₁₂ i)*(b^clusterGrowth O)^n := by
    rw [← growth_prod O n,mul_assoc,← prod_mul_distrib]
    have hc : C₀^p = ∏ _i : Fin p, C₀ := by rw [prod_const,card_univ,Fintype.card_fin]
    rw [hc,← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => amount_nonneg ..) fun i _ =>
      (h₀ _).trans (mul_le_mul_of_nonneg_left (h₁₂ i n) hC₀)
  have habove (i) : V.Above a M (γ i) (g i) := by
    apply above_rep
    refine Fin.cases ?_ (fun i => ?_) i
    · exact V.above_high a M T x
    · exact batch_above a M V O n i
  have he : joint a M f X = joint a M g X := (Product.group_agrees a M _ fun i =>
    (Product.representative_agrees a M (f i)).symm.map (linear (S (X i)))).scalar (reading s.dynamics.Q)
  have hs := h₂ n' X g hX hX' habove
  have hsum : ∑ i, γ i = T+∑ i, (O i).energy := Fin.sum_univ_succ γ
  have hprod : ∏ i, amount v M l₂ j₂ (g i) ≤ R₁*(C₀^p*∏ i, C₁₂ i)*(b^G)^n := by
    rw [Fin.prod_univ_succ]
    refine (mul_le_mul hx ho (prod_nonneg fun _ _ => amount_nonneg ..) (by positivity)).trans_eq ?_
    dsimp only [G]
    rw [pow_add b (clusterGrowth P+3),mul_pow]
    ring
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
    _ = H*(R₁*(C₀^p*∏ i, C₁₂ i))*(b^G)^e*(pathRate m (∑ i, γ i) N₂ n'*(b^G)^n') := by ring
    _ ≤ H*(R₁*(C₀^p*∏ i, C₁₂ i))*(b^G)^e*(F*((b^A)⁻¹)^n') :=
      mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
