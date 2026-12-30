module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Flight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Place
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Corner combinations with unequal far corners are close to those with
equal far corners. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

theorem uneven {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∃ C > (0:ℝ), ∃ d > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ' : ℝ} (h : Reported ν p P κ δ'), δ' ≤ δ →
        ∀ (n R : ℕ) (b : Site), 2 ≤ R → (∀ j, (R:ℤ) ≤ b j) → ∑ j, (b j - R).toNat = n →
        ‖h.vector (fun x => cut P x 0 b) - h.vector (corner P R)‖ ≤ n*(C*exp (-(d*R))) := by
  obtain ⟨δ,hδ,hstep⟩ := face_step hν
  refine ⟨δ,hδ,fun κ hκ hκ' => ?_⟩
  obtain ⟨C,hC,d,hd,hstep⟩ := hstep 2 two_pos κ hκ hκ'
  refine ⟨C,hC,d,hd,?_⟩
  intro A _ _ _ _ L p P δ' h hδ' n R
  induction n with
  | zero =>
    intro b _ hb hn
    have hn := sum_eq_zero_iff.mp hn
    have he : b = fun _ => (R:ℤ) := funext fun j => by
      have h₁ := hn j (mem_univ j)
      have h₂ := hb j
      omega
    subst he
    change ‖h.vector (corner P R) - h.vector (corner P R)‖ ≤ _
    simp
  | succ n ih =>
    intro b hR hb hn
    obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin 3)) b univ_nonempty
    have hj₁ : (R:ℤ) < b j := by
      by_contra hc
      have : ∑ j, (b j - R).toNat = 0 := sum_eq_zero fun i _ => by
        have := hj i (mem_univ i)
        omega
      omega
    obtain ⟨r,hr⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg R).trans hj₁.le)
    let b' := update b j (b j-1)
    have hb' (i : Fin 3) : (R:ℤ) ≤ b' i := by
      by_cases hi : i = j
      · subst hi
        rw [show b' i = b i-1 from update_self ..]
        omega
      · rw [show b' i = b i from update_of_ne hi ..]
        exact hb i
    have hn' : ∑ i, (b' i - R).toNat = n := by
      rw [← add_sum_erase univ _ (mem_univ j)] at hn ⊢
      rw [show b' j = b j-1 from update_self ..,sum_congr rfl fun i hi => by
        rw [show b' i = b i from update_of_ne (ne_of_mem_erase hi) ..]]
      omega
    have h₁ := ih b' hR hb' hn'
    have h₂ := hstep h hδ' 0 b j r (by simpa using hr) (by omega) fun i => by
      have := hj i (mem_univ i)
      simp only [Pi.zero_apply,sub_zero]
      omega
    have hl (b : Site) (hb : ∀ i, b i ≤ r) : Local r fun x => cut P x 0 b :=
      local_cut h.positive h.floor h.one fun i => ⟨by simp,hb i⟩
    have hl₁ := hl b fun i => by have := hj i (mem_univ i); omega
    have hl₂ := hl b' fun i => by
      by_cases hi : i = j
      · subst hi
        rw [show b' i = b i-1 from update_self ..]
        omega
      · rw [show b' i = b i from update_of_ne hi ..]
        have := hj i (mem_univ i)
        omega
    have h₃ := (vector_extent h (hl₁.sub hl₂)).trans h₂
    rw [h.vector_sub hl₁ hl₂] at h₃
    have h₄ : exp (-(d*r)) ≤ exp (-(d*R)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hd.le))
      exact_mod_cast (show R ≤ r by omega)
    calc
      _ = ‖(h.vector (fun x => cut P x 0 b) - h.vector fun x => cut P x 0 b') +
          (h.vector (fun x => cut P x 0 b') - h.vector (corner P R))‖ := by rw [sub_add_sub_cancel]
      _ ≤ C*exp (-(d*R)) + n*(C*exp (-(d*R))) :=
        (norm_add_le _ _).trans (add_le_add (h₃.trans (mul_le_mul_of_nonneg_left h₄ hC.le)) h₁)
      _ = _ := by push_cast; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
