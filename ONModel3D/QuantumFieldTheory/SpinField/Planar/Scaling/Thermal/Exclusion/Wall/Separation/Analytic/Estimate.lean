module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Widths

/-! A displacement may be made before taking the physical limit.
A polynomial bound on the original point at fixed radii gives the
same bound with one extra inverse radius per difference. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter NonGaussian
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Shell (mirror)
open StatisticalMechanics.PhaseDiagram.XY (freeState)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {X : ι → Observable} {p : ℕ} {C : ℝ}

theorem Widths.displaced (h : Widths l N p C X) (ht : Current.BoundedTwist)
    (hn : Tendsto N l atTop) (hc : 0 < C) (n : ℕ) :
    ∃ E > (0:ℝ), ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ i in l,
      let w := ⌊s*N i⌋₊
      ∀ L : ℕ, 16*(n+1)*w ≤ L → L ≤ N i → ∀ I : List Site,
        I.length = n → (∀ u ∈ I, u ∈ box w) →
        (L:ℝ)^(p+n) * prediction (jumps I (X i)) L ≤ (w:ℝ)^n * ((N i:ℝ)^p * E) := by
  obtain ⟨B,hB,hb⟩ := h.uniform ht hn hc
  obtain ⟨K,hK,hk⟩ := coarse_price ht p n
  let A := 8*(n+1)
  let F := (A:ℝ)^(p+n)*C+B
  have hA : 0 < A := by unfold A; positivity
  have hF : 0 < F := by unfold F; positivity
  refine ⟨K*F,by positivity,fun s hs hs' => ?_⟩
  have hw : Tendsto (fun i => ⌊s*N i⌋₊) l atTop := (tendsto_nat_floor_mul_atTop _ hs).comp hn
  have hr : Tendsto (fun i => A*⌊s*N i⌋₊) l atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ hA) hw
  filter_upwards [h s hs hs',hw.eventually_ge_atTop 2,hr.eventually hk,hb s hs]
    with i h₀ hw' hr' hm
  intro w L hl hL I hi hu
  let r := A*w
  have h₁ : 2 ≤ w := hw'
  have h₂ : n ≤ n*w := Nat.le_mul_of_pos_right _ (by omega)
  have he : r = 8*(n*w+w) := by unfold r A; ring
  rw [show 16*(n+1)*w = 2*r by rw [he]; ring] at hl
  obtain ⟨hX,hx,hp⟩ := h₀
  have hseed : (r:ℝ)^(p+n) * prediction (X i) w ≤ (w:ℝ)^n * ((N i:ℝ)^p * F) := by
    have h₃ : (w:ℝ)^p * prediction (X i) w ≤ (N i:ℝ)^p * C := by
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity : 0 ≤ s*N i)) p)
        (prediction_nonneg ..)).trans ?_
      rw [mul_pow,mul_comm (s^p),mul_assoc]
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ (w:ℝ)^n * (A:ℝ)^(p+n))
    rw [show r = A*w from rfl,Nat.cast_mul,mul_pow,pow_add (w:ℝ)]
    refine (le_of_eq ?_).trans (h₄.trans ?_)
    · ring
    unfold F
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB.le) (by positivity)) (by positivity))
  have hm' (k : ℕ) (hlo : r/2 ≤ k) (hhi : k ≤ L) :
      (k:ℝ)^p * mirror (freeState betaChi) (X i) k ≤ (N i:ℝ)^p * F := by
    have h₃ : s*N i ≤ k := by
      have h₄ : s*N i < (w:ℝ)+1 := Nat.lt_floor_add_one _
      exact h₄.le.trans (by exact_mod_cast (show w+1 ≤ k by omega))
    exact (hm k h₃ (hhi.trans hL)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity))
  exact (hr' h₁ (by change 2*(w+n+n*w) ≤ r; omega)
    (by change n*w+4*w < r; omega) hl (by positivity) hi hu hX hx hseed hm').trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
