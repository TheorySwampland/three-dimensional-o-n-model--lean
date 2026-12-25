module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Turn

/-! The moments of plateau/tilted.md (5): the mean of one or two planar coordinates in
the source of the amplitude `a` in terms of the moments in the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Filter MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value rotateAll value_rotate labels)
open FixedCenter.Large.Charge
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped Topology ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j k : Fin N}
  {f : I → ℝ} {S : Finset I} {t : ℝ}

/-- At the angle zero every isometry fixing the first axis is a symmetry. -/
theorem wheel_fixed (i k : Fin N) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hU : ∀ (σ : I → Spin N) x, (rotateAll U σ x).val i = (σ x).val i)
    {F G : C(I → Spin N, ℂ)} (h : ∀ σ, F (rotateAll U σ) = G σ) :
    wheel u v J i k S f t 0 F = wheel u v J i k S f t 0 G := by
  rw [wheel, ← cmean_rotate U (continuous_wheel i k S f t 0 F)]
  refine congrArg _ (funext fun σ => ?_)
  rw [h]
  congr 2
  have hp : part i S f (rotateAll U σ) = part i S f σ :=
    Finset.sum_congr rfl fun x _ => by rw [hU]
  simp only [turned, axisPart, ContinuousMap.coe_mk, hp, Complex.sin_zero, zero_mul]

theorem wheel_flip (i k : Fin N) {c : Fin N} (hc : c ≠ i) {F : C(I → Spin N, ℂ)}
    (h : ∀ σ, F (rotateAll (Pairing.flip c) σ) = -F σ) : wheel u v J i k S f t 0 F = 0 := by
  have hs := wheel_fixed (u := u) (v := v) (J := J) (S := S) (f := f) (t := t) i k (Pairing.flip c)
    (fun σ x => by
      change Pairing.flip c (σ x).val i = _
      rw [Pairing.flip_apply, ite_eq_right hc.symm]) (F := F) (G := (-1 : ℂ) • F) (fun σ => by simp [h])
  rw [wheel_smul] at hs
  linear_combination hs / 2

omit [Fintype I] in
theorem comp_flip (c d : Fin N) (x : I) (σ : I → Spin N) :
    comp d x (rotateAll (Pairing.flip c) σ) = (if d = c then -1 else 1) * comp d x σ := by
  change ((Pairing.flip c (σ x).val d : ℝ) : ℂ) = _
  rw [Pairing.flip_apply]
  split_ifs <;> simp [comp]

/-- A planar coordinate with an arbitrary coefficient of the second axis. -/
def lin (i j : Fin N) (ε : ℂ) (x : I) : C(I → Spin N, ℂ) := comp i x + ε • comp j x

variable (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

include hij hik hjk

theorem comp_turn (θ : ℝ) (ε : ℂ) (x : I) (σ : I → Spin N) :
    lin i j ε x (rotateAll (((plane hik).single i).turn.rotation θ) σ) =
      Complex.cos θ * comp i x σ - Complex.sin θ * comp k x σ + ε * comp j x σ := by
  have h := rotate_components hik θ x σ
  rw [lin, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  simp only [comp, ContinuousMap.coe_mk]
  rw [h.1, h.2.2 j hij.symm hjk]
  push_cast
  ring

theorem moment_one (θ ε : ℂ) (x : I) : wheel u v J i k S f t θ (lin i j ε x) =
    Complex.cos θ * wheel u v J i k S f t 0 (comp i x) := by
  refine entire_eq (differentiable_wheel _) (Complex.differentiable_cos.mul_const _) (fun θ => ?_) θ
  rw [wheel_real hik θ (G := Complex.cos θ • comp i x + ((-Complex.sin θ) • comp k x + ε • comp j x))
    fun σ => by rw [comp_turn hij hik hjk]; simp only [ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul]; ring]
  rw [wheel_add, wheel_add, wheel_smul, wheel_smul, wheel_smul,
    wheel_flip i k hik.symm (F := comp k x) (fun σ => by rw [comp_flip]; simp),
    wheel_flip i k hij.symm (F := comp j x) (fun σ => by rw [comp_flip]; simp)]
  ring

theorem moment_equal (x y : I) : wheel u v J i k S f t 0 (comp k x * comp k y) =
    wheel u v J i k S f t 0 (comp j x * comp j y) := by
  refine wheel_fixed i k (((plane hjk).single j).turn.rotation (Real.pi / 2)) (fun σ x =>
    (rotate_components hjk (Real.pi / 2) x σ).2.2 i hij hik) fun σ => ?_
  have hx := (rotate_components hjk (Real.pi / 2) x σ).2.1
  have hy := (rotate_components hjk (Real.pi / 2) y σ).2.1
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply]
  simp only [comp, ContinuousMap.coe_mk]
  rw [hx, hy, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp

theorem moment_two (θ ε ε' : ℂ) (x y : I) :
    wheel u v J i k S f t θ (lin i j ε x * lin i j ε' y) =
      Complex.cos θ ^ 2 * wheel u v J i k S f t 0 (comp i x * comp i y) +
        (Complex.sin θ ^ 2 + ε * ε') * wheel u v J i k S f t 0 (comp j x * comp j y) := by
  refine entire_eq (differentiable_wheel _) (((Complex.differentiable_cos.pow 2).mul_const _).add
    (((Complex.differentiable_sin.pow 2).add_const _).mul_const _)) (fun θ => ?_) θ
  have hz (a b : Fin N) (c : ℂ) (h : a ≠ b) (hb : b ≠ i) (x y : I) :
      wheel u v J i k S f t 0 (c • (comp a x * comp b y)) = 0 := by
    rw [wheel_smul, wheel_flip i k hb (F := comp a x * comp b y) fun σ => by
      rw [ContinuousMap.mul_apply, comp_flip, comp_flip]; simp [h], mul_zero]
  have hz' (a b : Fin N) (c : ℂ) (h : a ≠ b) (hb : a ≠ i) (x y : I) :
      wheel u v J i k S f t 0 (c • (comp a x * comp b y)) = 0 := by
    rw [mul_comm]; exact hz b a c h.symm hb y x
  rw [wheel_real hik θ (G := Complex.cos θ ^ 2 • (comp i x * comp i y) +
    (Complex.sin θ ^ 2 • (comp k x * comp k y) + ((ε * ε') • (comp j x * comp j y) +
      ((-(Complex.cos θ * Complex.sin θ)) • (comp i x * comp k y) +
        ((-(Complex.sin θ * Complex.cos θ)) • (comp k x * comp i y) +
          ((Complex.cos θ * ε') • (comp i x * comp j y) + ((ε * Complex.cos θ) • (comp j x * comp i y) +
            ((-(Complex.sin θ * ε')) • (comp k x * comp j y) +
              (-(ε * Complex.sin θ)) • (comp j x * comp k y))))))))) fun σ => by
    rw [ContinuousMap.mul_apply, comp_turn hij hik hjk, comp_turn hij hik hjk]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      smul_eq_mul]
    ring]
  simp only [wheel_add]
  rw [hz i k _ hik hik.symm, hz' k i _ hik.symm hik.symm, hz i j _ hij hij.symm,
    hz' j i _ hij.symm hij.symm, hz k j _ hjk.symm hij.symm, hz j k _ hjk hik.symm, wheel_smul,
    wheel_smul, wheel_smul, moment_equal hij hik hjk]
  change _ = Complex.cos θ ^ 2 * _ + (Complex.sin θ ^ 2 + ε * ε') * _
  ring

omit hij hjk in
theorem moment_zero (θ : ℂ) : wheel u v J i k S f t θ 1 = wheel u v J i k S f t 0 1 :=
  entire_eq (differentiable_wheel _) (differentiable_const _)
    (fun θ => wheel_real hik θ fun _ => rfl) θ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
