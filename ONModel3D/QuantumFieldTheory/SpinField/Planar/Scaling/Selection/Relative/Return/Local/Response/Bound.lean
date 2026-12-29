module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Output.Iteration
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centered two-point insertion is absolutely summable on the stationary quotient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Finset Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Neutral (center center_apply)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap shiftMap_zero unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open LocalTest (regular blend blend_comm blend_unit)
open Band (Spectrum)
open Band.Path (Priced amount amount_nonneg amount_mono pathRate pathRate_nonneg)
open Digit.Hole (ShiftedTail)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m : ℝ)
local notation "e₀" => (embed (unitTest v.estimates) : Test)

private theorem joint_pair (u : Site) (x y : Test) :
    Product.joint a M ![x, y] ![0, u] = a.eval M (Pair.raw s u x y) := by
  change a.eval M (reading s.dynamics.Q (Product.groupedSeries s (Product.indices 2)
    ![x, y] ![0, u])) = _
  rw [show Product.indices 2 = [0, 1] by decide, Product.groupedSeries_cons,
    Product.groupedSeries_cons]
  change a.eval M (reading s.dynamics.Q (blend (linear (shiftMap v.fixed v.homogeneous 0) x)
    (blend (linear (shiftMap v.fixed v.homogeneous u) y) e₀))) = _
  have he (F : Test) : blend F e₀ = F := blend_unit F v.estimates
  have hx : linear (shiftMap v.fixed v.homogeneous 0) x = x := by
    apply Series.ext
    intro d
    rw [term_linear, shiftMap_zero, one_apply_eq_self]
  rw [he, Pair.raw_apply, hx]

private theorem pair_unit (u : Site) (y : Test) :
    Pair.raw s u e₀ y = reading s.dynamics.Q y := by
  have he (F : Test) : blend F e₀ = F := blend_unit F v.estimates
  rw [Pair.raw_apply, blend_comm, he, reading_translate]

private theorem pair_center (u : Site) (x y : Test)
    (hy : a.eval M (reading s.dynamics.Q y) = 0) :
    a.eval M (Pair.raw s u (center s x) y) = a.eval M (Pair.raw s u x y) := by
  rw [center_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, map_sub, map_mul, pair_unit u y, hy, mul_zero, sub_zero]

theorem summable (V : Spectrum s 3) (hs : ShiftedTail v) (L : Dual ℝ B) :
    ∃ k j : ℕ, 2 ≤ j ∧ ∃ C ≥ (0 : ℝ), ∀ x y : Test,
      V.Above a M 3 y → a.eval M (reading s.dynamics.Q y) = 0 →
        let f : Site → ℝ := fun u => L (a.eval M (Pair.raw s u x y))
        Summable f ∧ (∑' u, |f u|) ≤ C * amount v M k j x * amount v M k j y := by
  obtain ⟨δ, hδ, hδ₁, hcenter⟩ := center_above V a M
  let γ : Fin 2 → ℝ := ![δ, 3]
  have hγ (i : Fin 2) : γ i ≤ 3 := by
    fin_cases i
    · exact hδ₁.trans (by norm_num)
    · exact le_rfl
  have hb : 1 < b := one_lt_two.trans v.wide
  have hb' : 1 < width m := Nat.one_lt_cast.mp hb
  obtain ⟨N, l, j, hj, H, hH, hfar⟩ := Product.separated a M V hs hγ L b
  obtain ⟨l₀, j₀, hj₀, H₀, hH₀, hnear⟩ := Product.joint_bound a M L 2 b (δ + 3)
  obtain ⟨C₀, hC₀, hsum⟩ := @shell_sum (width m) hb' (δ + 3) (by linarith) N
  let K := max l l₀
  let P := max j j₀
  have hP : 2 ≤ P := hj.trans (le_max_left _ _)
  obtain ⟨K₁, P₁, hP₁, D, hD, hD₁⟩ := Product.center_priced s M K hP
  let k := max K K₁
  let p := max P P₁
  let C := max H H₀
  have hC : 0 ≤ C := hH.trans (le_max_left _ _)
  refine ⟨k, p, hP.trans (le_max_left _ _), C₀ * (C * D), by positivity, ?_⟩
  intro x y hy hy₀ f
  let A₀ := C * D * amount v M k p x * amount v M k p y
  have hA₀ : 0 ≤ A₀ := mul_nonneg (mul_nonneg (mul_nonneg hC hD) (amount_nonneg ..)) (amount_nonneg ..)
  have hX : amount v M K P (center s x) ≤ D * amount v M k p x :=
    (hD₁ x).trans (mul_le_mul_of_nonneg_left
      (amount_mono hP₁ (le_max_right _ _) (le_max_right _ _) x) hD)
  have hY : amount v M K P y ≤ amount v M k p y :=
    amount_mono hP (le_max_left _ _) (le_max_left _ _) y
  have pay {l' j' : ℕ} (hj' : 2 ≤ j') (hl' : l' ≤ K) (hp' : j' ≤ P)
      {E R : ℝ} (hE : E ≤ C) (hR : 0 ≤ R) :
      E * R * (amount v M l' j' (center s x) * amount v M l' j' y) ≤ A₀ * R := calc
    _ ≤ (C * R) * ((D * amount v M k p x) * amount v M k p y) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hE hR)
        (mul_le_mul ((amount_mono hj' hp' hl' (center s x)).trans hX)
          ((amount_mono hj' hp' hl' y).trans hY) (amount_nonneg ..)
          (mul_nonneg hD (amount_nonneg ..)))
        (mul_nonneg (amount_nonneg ..) (amount_nonneg ..)) (mul_nonneg hC hR)
    _ = _ := by dsimp [A₀]; ring_nf
  have h₀ : |f 0| ≤ A₀ := by
    have hp₀ : Product.Placed m b 0 (![0, 0] : Fin 2 → Site) := by
      constructor
      · intro i
        fin_cases i <;> change ‖(0 : Site)‖ ≤ _ <;>
          simpa only [norm_zero, pow_zero, mul_one] using (zero_lt_one.trans hb).le
      · intro hi
        exact (Nat.lt_irrefl 0 hi).elim
    have h := (hnear 0 _ hp₀ (![center s x, y] : Fin 2 → Test)).2 rfl
    rw [joint_pair, pair_center a M 0 x y hy₀, Fin.prod_univ_two] at h
    change |f 0| ≤ H₀ * (amount v M l₀ j₀ (center s x) * amount v M l₀ j₀ y) at h
    have hp₁ := pay hj₀ (le_max_right _ _) (le_max_right _ _) (le_max_right H H₀) (R := 1) zero_le_one
    exact h.trans (by simpa only [mul_one] using hp₁)
  have hf (n : ℕ) (u : Site) (hn : b ^ n ≤ ‖u‖) (hu : ‖u‖ ≤ b ^ (n + 1)) :
      |f u| ≤ A₀ * ((n : ℝ) + 1) ^ N * (b ^ (-(δ + 3))) ^ n := by
    let z : Fin 2 → Site := ![0, u]
    let g : Fin 2 → Test := ![center s x, y]
    have hz (i : Fin 2) : ‖z i‖ ≤ b * b ^ n := by
      fin_cases i
      · change ‖(0 : Site)‖ ≤ _
        rw [norm_zero]
        positivity
      · change ‖u‖ ≤ _
        rwa [← pow_succ']
    have hgap (i j : Fin 2) (hij : i ≠ j) : b ^ n ≤ ‖z i - z j‖ := by
      fin_cases i <;> fin_cases j <;> try contradiction
      · change b ^ n ≤ ‖(0 : Site) - u‖
        simpa only [zero_sub, norm_neg] using hn
      · change b ^ n ≤ ‖u - 0‖
        simpa only [sub_zero] using hn
    have habove (i : Fin 2) : V.Above a M (γ i) (g i) := by
      fin_cases i
      · exact hcenter x
      · exact hy
    have h := hfar n z g hz hgap habove
    change |L (Product.joint a M ![center s x, y] ![0, u])| ≤ _ at h
    rw [joint_pair, pair_center a M u x y hy₀, Fin.sum_univ_two, Fin.prod_univ_two] at h
    change |f u| ≤ H * pathRate m (δ + 3) N n *
      (amount v M l j (center s x) * amount v M l j y) at h
    exact (h.trans (pay hj (le_max_left ..) (le_max_left ..) (le_max_left ..)
      (pathRate_nonneg m (δ + 3) N n))).trans_eq (mul_assoc A₀ _ _).symm
  obtain ⟨hf₁, hf₂⟩ := hsum hA₀ h₀ hf
  exact ⟨hf₁, hf₂.trans_eq (by dsimp [A₀]; ring_nf)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
