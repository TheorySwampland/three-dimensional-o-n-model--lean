module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Multiply.Formal

/-! In a separated configuration of radius proportional to the common
scale, record a bound exponential in depth with one seminorm per
label. The indices of that seminorm do not depend on positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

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
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Band.Path (amount amount_mono amount_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)

variable {M q k p : ℕ} {K θ ρ : ℝ} {J H : List (Fin q)}
    {F G : (Fin q → Series (Fin r) (regular v.fixed)) → (Fin q → Site) →
      Series (Fin r) (regular v.fixed)}

structure Placed (m : ℕ) (K : ℝ) (n : ℕ) (y : Fin q → Site) : Prop where
  radius : ∀ i, ‖y i‖ ≤ K*(width m:ℝ)^n
  gap : 0 < n → ∀ i j, i ≠ j → (width m:ℝ)^n/2 ≤ ‖y i-y j‖

def Price (v : Model Q Δ m A) (M : ℕ) (K : ℝ) (J : List (Fin q))
    (k p : ℕ) (θ : ℝ) (N : ℕ)
    (F : (Fin q → Series (Fin r) (regular v.fixed)) → (Fin q → Site) →
      Series (Fin r) (regular v.fixed)) : Prop :=
  ∃ l j : ℕ, 2 ≤ j ∧ ∃ C ≥ (0:ℝ),
    ∀ n ≥ N, ∀ y : Fin q → Site, Placed m K n y →
      ∀ (f : Fin q → Series (Fin r) (regular v.fixed)) (B : Fin q → ℝ), (∀ i, amount v M l j (f i) ≤ B i) →
        amount v M k p (F f y) ≤ C*θ^n*(J.map B).prod

def GrowthAt (v : Model Q Δ m A) (M : ℕ) (K : ℝ) (J : List (Fin q))
    (F : (Fin q → Series (Fin r) (regular v.fixed)) → (Fin q → Site) →
      Series (Fin r) (regular v.fixed)) : Prop :=
  ∀ k p : ℕ, 2 ≤ p → ∃ θ > (0:ℝ), Price v M K J k p θ 0 F

def DecaysAt (v : Model Q Δ m A) (M : ℕ) (K : ℝ) (J : List (Fin q))
    (F : (Fin q → Series (Fin r) (regular v.fixed)) → (Fin q → Site) →
      Series (Fin r) (regular v.fixed)) : Prop :=
  ∀ k p : ℕ, 2 ≤ p → ∀ θ > (0:ℝ), Price v M K J k p θ 0 F
theorem prod_nonneg_of_amount {f : Fin q → Series (Fin r) (regular v.fixed)} {B : Fin q → ℝ}
    (hB : ∀ i, amount v M k p (f i) ≤ B i) (J : List (Fin q)) : 0 ≤ (J.map B).prod := by
  induction J with
  | nil => exact zero_le_one
  | cons i J ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_nonneg ((amount_nonneg ..).trans (hB i)) ih

theorem Price.mono (h : Price v M K J k p θ 0 F) (hθ : 0 ≤ θ) (he : θ ≤ ρ) :
    Price v M K J k p ρ 0 F := by
  obtain ⟨l,j,hj,C,hC,h⟩ := h
  refine ⟨l,j,hj,C,hC,fun n hn y hy f B hB => (h n hn y hy f B hB).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ he n) hC)
    (prod_nonneg_of_amount hB J)

theorem Price.combine {Z : (Fin q → Test) → (Fin q → Site) → Test}
    (hF : Price v M K J k p θ 0 F) (hG : Price v M K J k p θ 0 G)
    (h : ∀ f y, amount v M k p (Z f y) ≤
      amount v M k p (F f y) + amount v M k p (G f y)) :
    Price v M K J k p θ 0 Z := by
  obtain ⟨l,j,hj,C,hC,hf⟩ := hF
  obtain ⟨l',j',hj',D,hD,hg⟩ := hG
  refine ⟨max l l',max j j',hj.trans (le_max_left ..),C+D,add_nonneg hC hD,
    fun n hn y hy f B hB => ?_⟩
  rw [add_mul,add_mul]
  exact (h f y).trans (add_le_add
    (hf n hn y hy f B (fun i =>
      (amount_mono hj (le_max_left ..) (le_max_left ..) (f i)).trans (hB i)))
    (hg n hn y hy f B (fun i =>
      (amount_mono hj' (le_max_right ..) (le_max_right ..) (f i)).trans (hB i))))
theorem Price.blend (hp : 2 ≤ p)
    (hF : Price v M K J (k+1) (2*p) θ 0 F) (hG : Price v M K H (k+1) (2*p) ρ 0 G) :
    Price v M K (J ++ H) k p (θ*ρ) 0 (fun f y => blend (F f y) (G f y)) := by
  obtain ⟨l,j,hj,C,hC,hf⟩ := hF
  obtain ⟨l',j',hj',D,hD,hg⟩ := hG
  obtain ⟨E,hE,he⟩ := blend_amount (r := r) v M k hp
  refine ⟨max l l',max j j',hj.trans (le_max_left ..),E*(C*D),by positivity,
    fun n hn y hy f B hB => ?_⟩
  have hx := hf n hn y hy f B fun i =>
    (amount_mono hj (le_max_left ..) (le_max_left ..) (f i)).trans (hB i)
  have hz := hg n hn y hy f B fun i =>
    (amount_mono hj' (le_max_right ..) (le_max_right ..) (f i)).trans (hB i)
  refine (he _ _).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul hx hz (amount_nonneg ..) ((amount_nonneg ..).trans hx)) hE).trans_eq ?_)
  rw [List.map_append,List.prod_append,mul_pow]
  ring

theorem Price.fill {N : ℕ} (h : Price v M K J k p θ N F)
    (hθ : 0 < θ) (hg : GrowthAt v M K J F) (hp : 2 ≤ p) :
    Price v M K J k p θ 0 F := by
  obtain ⟨l,j,hj,C,hC,ht⟩ := h
  obtain ⟨σ,hσ,l',j',hj',D,hD,h'⟩ := hg k p hp
  let U := max 1 (σ/θ)
  have hU : 1 ≤ U := le_max_left ..
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  refine ⟨max l l',max j j',hj.trans (le_max_left ..),C + D*U^N,by positivity,
    fun n hn y hy f B hB => ?_⟩
  have hmul := prod_nonneg_of_amount hB J
  by_cases hN : N ≤ n
  · refine (ht n hN y hy f B (fun i =>
      (amount_mono hj (le_max_left ..) (le_max_left ..) (f i)).trans (hB i))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (pow_nonneg hθ.le _)) hmul
  have hb : σ^n ≤ U^N*θ^n := by
    rw [← div_le_iff₀ (pow_pos hθ _),← div_pow]
    exact (pow_le_pow_left₀ (div_nonneg hσ.le hθ.le) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hU (not_le.mp hN).le)
  refine (h' n hn y hy f B (fun i =>
    (amount_mono hj' (le_max_right ..) (le_max_right ..) (f i)).trans (hB i))).trans ?_
  apply mul_le_mul_of_nonneg_right _ hmul
  refine (mul_le_mul_of_nonneg_left hb hD).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (pow_nonneg hθ.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
