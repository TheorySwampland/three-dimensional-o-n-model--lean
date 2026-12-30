module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Decay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Atom
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Corner combinations with growing far corners converge exponentially
fast in every moment, uniformly in the width of the cells. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal
local notation "Ω" => SpinConfiguration 2

/-- The size of a function of spins and letters in one moment. -/
@[expose] def extent {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {L : ℕ}
    (P : Sensor A 0 L) (ν : ProbabilityMeasure Ω) (k : ℕ) (H : (Site → A) → Ω → ℝ) : ℝ :=
  lpNorm (lift H) k (joint (reader P) ν)

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L N : ℕ} {P : Sensor A 0 L} {ν : ProbabilityMeasure Ω} {k : ℕ} {F G : (Site → A) → Ω → ℝ}

omit [Nonempty A] in
theorem extent_nonneg : 0 ≤ extent P ν k F := lpNorm_nonneg

theorem extent_add (hF : Local N F) (hk : 1 ≤ k) :
    extent P ν k (fun x σ => F x σ + G x σ) ≤ extent P ν k F + extent P ν k G :=
  lpNorm_add_le (f := lift F) (g := lift G) (hF.memLp _ k) (by exact_mod_cast hk)

theorem extent_sum {I : Type*} (s : Finset I) {F : I → (Site → A) → Ω → ℝ}
    (hF : ∀ i ∈ s, Local N (F i)) (hk : 1 ≤ k) :
    extent P ν k (fun x σ => ∑ i ∈ s, F i x σ) ≤ ∑ i ∈ s, extent P ν k (F i) := by
  induction s using Finset.induction_on with
  | empty => exact (lpNorm_fun_zero _ _).le
  | insert i s hi ih =>
    simp only [sum_insert hi]
    refine (extent_add (hF i (mem_insert_self i s)) hk).trans ?_
    exact add_le_add le_rfl (ih fun j hj => hF j (mem_insert_of_mem hj))

omit [Nonempty A] in
theorem extent_sign (g : Fin 3 → Bool) (F : (Site → A) → Ω → ℝ) :
    extent P ν k (fun x σ => sign g * F x σ) = extent P ν k F := by
  have h := lpNorm_const_smul (sign g) (lift F) (joint (reader P) ν) (p := k)
  rw [coe_nnNorm,Real.norm_eq_abs,abs_sign,one_mul] at h
  exact h

theorem extent_power (hF : Local N F) (hk : 0 < k) :
    extent P ν k F ^ k = ∫ q, |lift F q|^k ∂joint (reader P) ν :=
  lpNorm_power (hF.memLp _ 1).aestronglyMeasurable hk

end

theorem local_mixed {A : Type} [Fintype A] {L N : ℕ} {P : Sensor A 0 L} {κ : ℝ} (hκ : 0 < κ)
    (hP : Floor P κ) (hκ' : κ ≤ 1) {S K J : Finset Site} (hS : S ⊆ box N) :
    Local N fun x => mixedLoad P x S K J := by
  have h (Q : Finset Site) (hQ : Q ⊆ S) : Local N fun x => load P x Q :=
    ⟨fun hw => funext fun σ => load_letters P (fun i hi => hw i (hS (hQ hi))) σ,
      fun w => measurable_load P w Q,_,fun w σ => load_growth hκ hP hκ' w Q σ⟩
  exact (((h S subset_rfl).sub (h _ sdiff_subset)).sub (h _ sdiff_subset)).add (h _ sdiff_subset)

/-- One face of the far corner is moved by one cell. -/
theorem face_step {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∃ C > (0:ℝ), ∃ d > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ' : ℝ} (_ : Reported ν p P κ δ'), δ' ≤ δ →
      ∀ (v b : Site) (j : Fin 3) (R : ℕ), b j - v j = R → 2 ≤ R → (∀ i, b i - v i ≤ R) →
      extent P ν k (fun x σ => cut P x v b σ - cut P x v (update b j (b j - 1)) σ) ≤
        C*exp (-(d*R)) := by
  obtain ⟨δ,hδ,hdecay⟩ := layer_decay hν Current.bounded_twist
  refine ⟨δ,hδ,fun k hk κ hκ hκ' => ?_⟩
  obtain ⟨C₀,hC₀⟩ := spread hν (2*k) (by omega)
  obtain ⟨C,hC,d,hd,hx⟩ := hdecay k hk C₀ hC₀ κ hκ hκ'
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨8*max 1 C,by positivity,d/k,by positivity,?_⟩
  intro A _ _ _ _ L p P δ' h hδ' v b j R hR hR₂ hb
  let I := univ.filter fun g : Fin 3 → Bool => g j = false
  let S (g : Fin 3 → Bool) := cells (v + step g) b
  let F (g : Fin 3 → Bool) (x : Site → A) (σ : Ω) : ℝ :=
    mixedLoad P x (S g) (slab (v + step g) b j (v j)) (slab (v + step g) b j (b j)) σ
  obtain ⟨N₀,hN₀⟩ := (eventually_subset_box (univ.biUnion S)).exists
  have hS (g : Fin 3 → Bool) : S g ⊆ box N₀ := fun u hu => hN₀ (mem_biUnion.mpr ⟨g,mem_univ g,hu⟩)
  let N := N₀+R+4
  have hSN (g : Fin 3 → Bool) : S g ⊆ box N := (hS g).trans (Critical.Cut.box_subset (by omega))
  have hloc (g : Fin 3 → Bool) : Local N (F g) := local_mixed hκ h.floor hκ' (hSN g)
  have hterm (g : Fin 3 → Bool) (hg : g ∈ I) : extent P ν k (F g) ≤ max 1 C*exp (-(d/k*R)) := by
    have hgj := (mem_filter.mp hg).2
    have hv : (v + step g) j = v j := by simp [step,hgj]
    have h₁ := (hx h.floor (h.records N) (v + step g) b j R (by rw [hv]; exact hR) hR₂ (fun i => by
      have := hb i
      rw [Pi.add_apply,step]
      split_ifs <;> omega) (hSN g) fun w hw u hu => (h.small N (by omega) u
        (Critical.Cut.box_subset (show N₀+R ≤ N-4 by omega) (translated_box_mem (hS g hw) hu))).trans hδ').2
    rw [hv] at h₁
    obtain ⟨B,hB⟩ := (hloc g).word_test
    have hT : Stress.Fixed.Gap.Report.Test
        (fun q : Word A N × Ω => |F g (extend q.1) q.2|^k) (B^k) :=
      ⟨hB.1.abs.pow_const k,fun q => by
        rw [abs_pow,abs_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB.2 q) k⟩
    have h₂ : extent P ν k (F g)^k ≤ C*exp (-(d*R)) := by
      rw [extent_power (hloc g) hk]
      refine le_trans (le_of_eq ?_) h₁
      refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_)) (h.integral hT)
      exact congrArg (|·|^k) ((hloc g).eq_lift q).symm
    have h₃ : C*exp (-(d*R)) ≤ (max 1 C*exp (-(d/k*R)))^k := by
      rw [mul_pow,← Real.exp_natCast_mul]
      have h₄ : (k:ℝ)*(-(d/k*R)) = -(d*R) := by field_simp
      rw [h₄]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hk.ne')
    exact (pow_le_pow_iff_left₀ extent_nonneg (by positivity) hk.ne').mp (h₂.trans h₃)
  have he : (fun x σ => cut P x v b σ - cut P x v (update b j (b j - 1)) σ) =
      fun (x : Site → A) σ => ∑ g ∈ I, sign g*F g x σ := funext fun x => funext fun σ => cut_step ..
  rw [he]
  refine (extent_sum I (fun g _ => (hloc g).const_mul _) hk).trans ?_
  simp only [extent_sign]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (card_filter_le _ _).trans (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
