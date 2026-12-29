module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Output.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Output.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path

/-! The full posterior of a separated cluster satisfies the bound
at the sum of the input energies, on its actual representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Module Finset
open Reference.Action
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Band (Spectrum)
open Band.Path (Ready placed placed_norm_le placed_sep walk amount amount_nonneg pathRate)
open Digit.Hole (ShiftedTail radius)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {γ : Fin q → ℝ}

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "b" => (width m : ℝ)

private theorem remaining_rate {B : ℝ} (hB : 2 ≤ B) (G : ℝ) (D : ℕ) :
    (2 : ℝ) ^ D * B ^ (-(G + D)) ≤ B ^ (-G) := by
  have hb := zero_lt_two.trans_le hB
  calc
    _ ≤ B ^ D * B ^ (-(G + D)) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ zero_le_two hB _) (Real.rpow_nonneg hb.le _)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hb]
      congr 1
      ring

theorem separated_output
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)
    (V : Spectrum s T) (hs : ShiftedTail v) (hγ : ∀ i, γ i ≤ T) (K : ℝ) (k : ℕ)
    {p : ℕ} (hp : 2 ≤ p) :
    ∃ N l j : ℕ, 2 ≤ j ∧ ∃ H ≥ (0 : ℝ),
      ∀ (n : ℕ) (x : Fin q → Site) (f : Fin q → Test) (c : Site),
        (∀ i, ‖x i‖ ≤ K * b ^ n) → (∀ i j, i ≠ j → b ^ n ≤ ‖x i - x j‖) →
        (∀ i, V.Above a M (γ i) (f i)) → c ∈ box (radius m n) →
        (∀ i, Ready m (2 * q + 2) (x i+c) n) →
        amount v M k p (representative a M
          (((posterior s) ^ n) (groupedSeries s (indices q) f (fun i => x i+c)))) ≤
          H * pathRate m (∑ i, γ i) N n * ∏ i, amount v M l j (f i) := by
  let G := ∑ i, γ i
  have hb : (2 : ℝ) < b := v.wide
  have hm : 1 ≤ m := by
    have h : 2 < width m := by exact_mod_cast hb
    unfold width at h
    omega
  obtain ⟨D, l₀, j₀, hj₀, C₀, hC₀, hpower⟩ := representative_power a M V hs k hp
  let W := G + (D : ℝ)
  have hrate : (2 : ℝ) ^ D * b ^ (-W) ≤ b ^ (-G) := remaining_rate hb.le G D
  obtain ⟨l₁, j₁, hj₁, C₁, hC₁, hjoint⟩ := joint_amount (M := M) s q (K+2) W l₀ hj₀
  obtain ⟨N, l, j, hj, H, hH, htotal⟩ := path_total V a M hs hγ
    (W := G) le_rfl l₁ hj₁ (mul_nonneg hC₀ hC₁)
  refine ⟨N, l, j, hj, H, hH, ?_⟩
  intro n x f c hx hd hf hc hr
  let X := outputStage s (indices q) f x c n
  let F (t : ℕ) := amount v M k p (representative a M (X t))
  have hy (t : ℕ) (ht : t ≤ n) : Placed m (K+2) (n-t) (placed m c t x) :=
    ⟨placed_norm_le hc hx ht, fun h i j hij => placed_sep hm (by omega) (hd i j hij)⟩
  have hzero : F 0 = amount v M k p (representative a M
      (((posterior s) ^ n) (groupedSeries s (indices q) f (fun i => x i+c)))) :=
    congrArg (fun z => amount v M k p (representative a M z))
      (output_stage_zero s (indices q) f x c n)
  rw [← hzero]
  refine (le_abs_self _).trans (htotal F n (fun i => x i+c) f hr hf ?_ ?_)
  · intro t ht
    let g (i : Fin q) := pathInput a M (x i+c) t (f i)
    let y := placed m c (t+1) x
    let d := n - (t+1)
    let R := ∏ i, amount v M l₁ j₁ (g i)
    have hR : 0 ≤ R := prod_nonneg fun i _ => amount_nonneg l₁ j₁ (g i)
    have hstep := representative_congr a M (output_stage_step a M (indices q) f x c ht)
    calc
      |F (t+1) - F t| ≤ amount v M k p (representative a M (X t - X (t+1))) :=
        representative_amount_diff a M k hp (X t) (X (t+1))
      _ = amount v M k p (representative a M (((posterior s) ^ d) (stepError s (indices q) g y))) :=
        congrArg (amount v M k p) hstep
      _ ≤ C₀ * amount v M l₀ j₀ (stepError s (indices q) g y) * ((2 : ℝ) ^ D) ^ d :=
        hpower d _
      _ ≤ C₀ * (C₁ * R * (b ^ (-W)) ^ d) * ((2 : ℝ) ^ D) ^ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((hjoint d y (hy (t+1) ht) g).1) hC₀) (by positivity)
      _ = (C₀*C₁) * R * ((2 : ℝ) ^ D * b ^ (-W)) ^ d := by rw [mul_pow]; ring
      _ ≤ (C₀*C₁) * R * (b ^ (-G)) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrate d)
          (mul_nonneg (mul_nonneg hC₀ hC₁) hR)
  · let g (i : Fin q) := representative a M (walk s (x i+c) n (f i))
    let y := placed m c n x
    have hy₀ : Placed m (K+2) 0 y := by simpa only [Nat.sub_self] using hy n le_rfl
    have hlast := representative_congr a M (output_stage_last a M (indices q) f x c n)
    have hfinal := hpower 0 (groupedSeries s (indices q) g y)
    simp only [pow_zero, one_apply_eq_self, mul_one] at hfinal
    calc
      |F n| = amount v M k p (representative a M (groupedSeries s (indices q) g y)) := by
        change |amount v M k p (representative a M (X n))| = _
        rw [abs_of_nonneg (amount_nonneg ..), hlast]
      _ ≤ C₀ * amount v M l₀ j₀ (groupedSeries s (indices q) g y) := hfinal
      _ ≤ C₀ * (C₁ * ∏ i, amount v M l₁ j₁ (g i)) :=
        mul_le_mul_of_nonneg_left ((hjoint 0 y hy₀ g).2 rfl) hC₀
      _ = (C₀*C₁) * ∏ i, amount v M l₁ j₁ (g i) := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
