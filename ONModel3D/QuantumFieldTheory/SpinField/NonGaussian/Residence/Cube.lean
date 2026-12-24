module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Log
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Mean

/-! A single translated cube in the inner half of each dyadic box
converts the conditional moment estimate to an axial reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open StatisticalMechanics.PhaseDiagram
open Bridge.Arm (IsVisit)
open Charge.Cube (diff l1_le)

variable {β : ℝ} [IsBoundaryPhase β]

local notation "μ" => XY.freeState β

variable (β) in
def mixedSum (P : Site → ℝ) (n : ℕ) : ℝ :=
  ∑ w ∈ box (2^n), envelope β w * P w

variable {P : Site → ℝ}

theorem mixedSum_nonneg (hp : IsVisit β P) (n : ℕ) :
    0 ≤ mixedSum β P n :=
  Finset.sum_nonneg fun w _ => mul_nonneg (envelope_nonneg w) (hp.pos w).le

def cube (r : ℕ) : Finset Site :=
  (box r).image (fun z => (Pi.single 0 (8 * (r:ℤ)) : Site) + z)

theorem cube_card (r : ℕ) : (cube r).card = (box r).card :=
  Finset.card_image_of_injective _ (add_right_injective _)

theorem cube_inner {r : ℕ} {x : Site} (hx : x ∈ cube r) :
    7*r ≤ (x 0).natAbs ∧ (∑ i, (x i).natAbs) ≤ 16*r := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  have hi := (Pressure.box_mem_iff _ _).mp hz 0
  have hl := l1_le hz
  rw [Fin.sum_univ_three] at hl ⊢
  simp only [Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
  omega

theorem cube_narrow {r : ℕ} {x y : Site} (hx : x ∈ cube r) (hy : y ∈ cube r) :
    (∑ i, ((x-y) i).natAbs) ≤ (y 0).natAbs := by
  have h := l1_le (diff le_rfl hx hy)
  exact h.trans ((show 3*(2*r) ≤ 7*r by omega).trans (cube_inner hy).1)

private theorem row_sum {r : ℕ} (x : Site) (hx : x ∈ cube r)
    (f : Site → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (∑ y ∈ cube r, f (x-y)) ≤ ∑ w ∈ box (16*r), f w := by
  have hi : Set.InjOn (fun y => x-y) (cube r : Set Site) :=
    fun _ _ _ _ he => sub_right_inj.mp he
  rw [← Finset.sum_image (f := f) hi]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => hf w)
  intro w hw
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
  exact diff (by omega) hx hy

theorem cube_sum_bound (hg : AxisLower β) (hp : IsVisit β P) (r : ℕ) :
    (∑ x ∈ cube r, P x)^2 ≤
      2 * ((cube r).card : ℝ) * (2 * Charge.mass μ (16*r) +
        8 * (∑ w ∈ box (16*r), envelope β w * P w)) := by
  refine (window_bound hg hp (cube r) (fun _ hx _ hy => cube_narrow hx hy)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  have hK := row_sum x hx (Charge.kernel μ) (Charge.kernel_nonneg Threshold.free_boundary)
  have hP := row_sum x hx (fun w => envelope β w * P w)
    (fun w => mul_nonneg (envelope_nonneg _) (hp.pos _).le)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,mul_assoc,← Finset.mul_sum,Charge.mass]
  linarith only [hK,hP]

theorem axial_square_cube (hg : AxisLower β) (hp : IsVisit β P)
    (hl : ∀ {u : ℕ} {z : Site}, (∑ i, (z i).natAbs) ≤ u → P (Pi.single 0 (u:ℤ)) ≤ P z)
    (r : ℕ) :
    ((16:ℝ)*r)^3 * P (Pi.single 0 ((16*r:ℕ):ℤ))^2 ≤
      65536 * (Charge.mass μ (16*r) + ∑ w ∈ box (16*r), envelope β w * P w) := by
  let a := P (Pi.single 0 ((16*r:ℕ):ℤ))
  let c : ℝ := (cube r).card
  let Y := Charge.mass μ (16*r)
  let T := ∑ w ∈ box (16*r), envelope β w * P w
  have hc : 0 < c := by
    unfold c
    rw [cube_card]
    exact Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  have ha : 0 < a := hp.pos _
  have hy : 0 < Y := Charge.mass_pos Threshold.free_boundary _
  have h₁ : c * a ≤ ∑ x ∈ cube r, P x := by
    dsimp only [c]
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun _ hx => hl (cube_inner hx).2
  have h₂ : c * a^2 ≤ 16 * (Y + T) := by
    apply le_of_mul_le_mul_left _ hc
    calc
      _ = (c * a)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h₁ 2
      _ ≤ 2 * c * (2 * Y + 8 * T) := cube_sum_bound hg hp r
      _ ≤ _ := by linarith only [mul_pos hc hy]
  have h₃ : (r:ℝ)^3 ≤ c := by
    unfold c
    rw [cube_card]
    exact_mod_cast Critical.cube_le_card_box r
  change _ * a^2 ≤ 65536 * (Y + T)
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg a)]

theorem axial_square_le (hg : AxisLower β) (hp : IsVisit β P)
    (hl : ∀ {u : ℕ} {z : Site}, (∑ i, (z i).natAbs) ≤ u → P (Pi.single 0 (u:ℤ)) ≤ P z)
    {n : ℕ} (hn : 4 ≤ n) :
    axialSquare P n ≤ 65536 * (Charge.mass μ (2^n) + mixedSum β P n) := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j + 4 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
  have hpow : (2:ℕ)^(j+4) = 16*2^j := by ring
  have hvol : (2:ℝ)^(3*(j+4)) = ((16:ℝ) * (↑(2^j:ℕ) : ℝ))^3 := by
    rw [mul_comm,pow_mul,← Nat.cast_ofNat (R := ℝ) (n := 16),← Nat.cast_mul,← hpow,
      Nat.cast_pow,Nat.cast_two]
  rw [axialSquare,mixedSum,hvol,hpow]
  exact axial_square_cube hg hp hl _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
