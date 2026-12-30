module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The expansion of a sum of inputs along the chain. The kernels of the
removed functions and all inputs decay in every moment, together with
the coefficients which are read from them. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Feedback Couple
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (power)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I]

/-- A linear map given by its values on the standard basis. -/
private def spanMap {F : Type*} [AddCommGroup F] [Module ℝ F] (f : I → F) : (I → ℝ) →ₗ[ℝ] F :=
  ∑ x, (LinearMap.proj x : (I → ℝ) →ₗ[ℝ] ℝ).smulRight (f x)

private theorem span_apply {F : Type*} [AddCommGroup F] [Module ℝ F] (f : I → F) (a : I → ℝ) :
    spanMap f a = ∑ x, a x • f x := by
  unfold spanMap
  rw [LinearMap.sum_apply]
  rfl

private theorem span_single {F : Type*} [AddCommGroup F] [Module ℝ F] (f : I → F) (x : I) :
    spanMap f (Pi.single x 1) = f x := by
  rw [span_apply,sum_eq_single_of_mem x (mem_univ x) fun y _ hy => by
    rw [Pi.single_eq_of_ne hy,zero_smul],Pi.single_eq_same,one_smul]

private theorem span_basis {F : Type*} [AddCommGroup F] [Module ℝ F] (f : (I → ℝ) →ₗ[ℝ] F)
    (a : I → ℝ) : f a = ∑ x, a x • f (Pi.single x 1) := by
  conv_lhs => rw [pi_eq_sum_univ' a]
  rw [map_sum]
  exact sum_congr rfl fun x _ => map_smul _ _ _

theorem Stage.expansion_recorded {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) {m : ℕ} (hm : 1 ≤ m)
    {C : ℝ} (hC : 0 < C) : ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∃ ρ₀ ∈ Set.Ioo (0:ℝ) 1, ∀ d, 0 < d → d ≤ d₀ → ∃ D > (0:ℝ), ∀ N : ℕ, ∃ S > (0:ℝ),
    ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] {s n : ℕ}
      {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ}
      {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → (I → ℝ) → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → I → ℝ} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ a t : ℕ, a+t < n+1 → ∀ i ≥ 4, Tree.Visits ν (q a).toMeasure id
        (power (Terminal.rule h.interior) t) i δ) →
      ∀ {Λ : ∀ i, (I → ℝ) →ₗ[ℝ] Hilbert (q i)}, Λ 0 = 0 → (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν
        (Λ (i+1) x) (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      (∀ i < n, ∀ x, low i x ∈ Even ν) → (∀ g b, c.mass (β g b) = c.mass b) →
      ∀ {z : ℕ → ∀ r, Word B r → ℝ} {d' : ℝ} {τ e : ℕ → ℝ}, 2*d ≤ d' → (∀ i ≤ n+1, 0 < e i) →
      (∀ i ≤ n+1, Admissible β (q i) ((N+1)*(2*(2*k))) d' (τ i) (z i)) →
      (∀ i ≤ n+1, (width m:ℝ)^(3*(n+1))*(S*(τ i*(2*τ i/e i)^N)) ≤ e i*ρ₀^(n+1)) →
      ∃ (M : ℕ → ℕ → (I → ℝ) →ₗ[ℝ] I → ℝ) (L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q j))
        (b : ℕ → ℕ → I → ℝ) (W : ∀ _ j : ℕ, Hilbert (q j)) (g : ℕ → ℕ → I → ∀ r, Word B r → ℝ)
        (w : ℕ → ℕ → ∀ r, Word B r → ℝ),
        (∀ a < n, ∀ y : I, ∀ l, M (a+1) (a+1+l+1) (Pi.single y 1) =
          kernelAt m (fun j => width (ℓ j)) low coef a (Pi.single y 1) l) ∧
        Expansion h.homogeneous (fun i => (h.reported i).entries_pos) h.push Λ M L
          (fun i => summed (q i) (z i)) b W ∧
        (∀ j ≤ n+1, ∀ i < j, ∀ x, Decays (q j) (2*k) d (D*ρ^(j-i)) (g i j x) ∧
          summed (q j) (g i j x) = L i j (Pi.single x 1)) ∧
        (∀ j ≤ n+1, ∀ i ≤ j, Decays (q j) (2*k) d (D*(e i*ρ^(j-i))) (w i j) ∧
          summed (q j) (w i j) = W i j) ∧
        (∀ j < n+1, ∀ i < j, ∀ a, ‖M i j a‖ ≤ D*ρ^(j-i)*‖a‖) ∧
        (∀ j < n+1, ∀ i ≤ j, ‖b i j‖ ≤ D*(e i*ρ^(j-i))) := by
  obtain ⟨δ₁,hδ₁,hinput⟩ := Stage.input (E := I → ℝ) hν hH hp hm hC
  obtain ⟨δ₂,hδ₂,hkernel⟩ := Stage.kernel_recorded (E := I → ℝ) hν hH hp m hC
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun k hk κ hκ => ?_⟩
  obtain ⟨d₁,hd₁,ρ₁,hρ₁,hinput⟩ := hinput k hk κ hκ
  obtain ⟨d₂,hd₂,D₂,hD₂,ρ₂,hρ₂,hkernel⟩ := hkernel k hk κ hκ
  let ρ := max ρ₁ (max ρ₂ (1/2))
  have hρ : 0 < ρ := lt_max_of_lt_left hρ₁.1
  have hρ' : ρ < 1 := max_lt hρ₁.2 (max_lt hρ₂.2 (by norm_num))
  have hle₁ : ρ₁ ≤ ρ := le_max_left _ _
  have hle₂ : ρ₂ ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have hle₃ : 1/2 ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,ρ,⟨hρ,hρ'⟩,ρ₁,hρ₁,fun d hd hdd => ?_⟩
  obtain ⟨D₁,hD₁,hinput⟩ := hinput d hd (hdd.trans (min_le_left _ _))
  let R := D₂*ρ⁻¹
  have hR : 0 < R := mul_pos hD₂ (inv_pos.mpr hρ)
  let D := D₁+(Fintype.card I+1)*R
  have hD : 0 < D := by positivity
  have hD₁' : D₁ ≤ D := le_add_of_nonneg_right (by positivity)
  have hRD : R ≤ D := by
    have : 0 ≤ Fintype.card I*R := by positivity
    unfold D
    linarith only [this,hD₁]
  have hIR : Fintype.card I*R ≤ D := by unfold D; linarith only [hR,hD₁]
  refine ⟨D,hD,fun N => ?_⟩
  obtain ⟨S₁,hS₁,hinput⟩ := hinput N
  refine ⟨S₁,hS₁,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη hvis Λ hΛ₀ hΛ hlow hflat z d' τ e hd' he hz
    hsmall
  let u (y : I) : I → ℝ := Pi.single y 1
  have hu (y : I) : ‖u y‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
    by_cases hx : x = y
    · subst hx
      rw [show u x x = 1 from Pi.single_eq_same _ _,norm_one]
    · rw [show u y x = 0 from Pi.single_eq_of_ne hx _,norm_zero]
      exact zero_le_one
  have hzero (i j : ℕ) (hij : i ≤ j) : h.run Λ i 0 (fun _ => 0) j = 0 := by
    have h₁ := h.run_sum (Λ := Λ) (a := i) (∅ : Finset ℕ) (fun _ => 0) (fun _ _ => 0) hij
    simpa only [sum_empty] using h₁
  have hker : ∀ i, i ≤ n → ∀ y : I, ∃ b : ℕ → I → ℝ, b i = 0 ∧
      (∀ a, i = a+1 → ∀ l, b (a+1+l+1) = kernelAt m (fun j => width (ℓ j)) low coef a (u y) l) ∧
      ∀ j, i < j → j ≤ n+1 →
      (∃ w, Decays (q j) (2*k) d (R*ρ^(j-i)) w ∧
        summed (q j) w = h.run Λ i (Λ i (u y)) b j) ∧ (j < n+1 → ‖b j‖ ≤ R*ρ^(j-i)) := by
    intro i hi y
    cases i with
    | zero =>
      refine ⟨fun _ => 0,rfl,fun a ha => by omega,fun j hij _ => ⟨⟨lone 0 0,?_,?_⟩,fun _ => ?_⟩⟩
      · have h₁ := lone_decays (p := q j) (k := 2*k) (r := 0) (d := d) (e := 0)
          (f := (0 : Word B 0 → ℝ)) le_rfl (fun _ => (abs_zero).le)
        rw [mul_zero] at h₁
        exact h₁.mono le_rfl le_rfl (by positivity)
      · rw [lone_summed,← Meet.Correction.expand_apply,map_zero,hΛ₀,LinearMap.zero_apply]
        exact (hzero 0 j hij.le).symm
      · rw [norm_zero]
        positivity
    | succ i =>
      obtain ⟨b,hb,hrecord,hdecay⟩ := hkernel h (hδ.trans (min_le_right _ _)) hη hΛ hlow hflat
        (show i < n by omega) (u y)
      have hne : u y ≠ 0 := by
        intro he
        have h₁ := congrFun he y
        rw [show u y y = 1 from Pi.single_eq_same _ _,Pi.zero_apply] at h₁
        exact one_ne_zero h₁
      refine ⟨b,hb,fun a ha => ?_,fun j hij hj => ?_⟩
      · obtain rfl : a = i := by omega
        exact hrecord hne
      obtain ⟨l,rfl⟩ : ∃ l, j = i+1+l+1 := ⟨j-(i+2),by omega⟩
      obtain ⟨⟨w,hw,hw'⟩,hb'⟩ := hdecay l (by omega)
      have hexpo : i+1+l+1-(i+1) = l+1 := by omega
      rw [hexpo]
      have hbound (x : ℝ) (hx₀ : 0 ≤ x) (hx : x ≤ ρ) : D₂*‖u y‖*x^l ≤ R*ρ^(l+1) := by
        have h₁ : R*ρ^(l+1) = D₂*ρ^l := by
          unfold R
          rw [pow_succ]
          field_simp
        rw [h₁]
        have h₂ : D₂*‖u y‖ ≤ D₂ := mul_le_of_le_one_right hD₂.le (hu y)
        exact mul_le_mul h₂ (pow_le_pow_left₀ hx₀ hx l) (pow_nonneg hx₀ l) hD₂.le
      exact ⟨⟨w,hw.mono le_rfl (hdd.trans (min_le_right _ _)) (hbound ρ₂ hρ₂.1.le hle₂),hw'⟩,
        fun hj' => (hb' (by omega)).trans (hbound (1/2) (by norm_num) hle₃)⟩
  have hin : ∀ i, i ≤ n+1 → ∃ b : ℕ → I → ℝ, ∀ j, i ≤ j → j ≤ n+1 →
      (∃ w, Decays (q j) (2*k) d (D₁*(e i*ρ₁^(j-i))) w ∧
        summed (q j) w = h.run Λ i (summed (q i) (z i)) b j) ∧
      (j < n+1 → ‖b j‖ ≤ D₁*(e i*ρ₁^(j-i))) := fun i hi =>
    hinput h (hδ.trans (min_le_left _ _)) hη hvis hΛ hd' (he i hi) (hz i hi) (hsmall i hi)
  choose! bk hbk₀ hrecord hbk using hker
  choose! bi hbi using hin
  have hg : ∀ i, i ≤ n → ∀ y j, i < j → j ≤ n+1 → ∃ w, Decays (q j) (2*k) d (R*ρ^(j-i)) w ∧
      summed (q j) w = h.run Λ i (Λ i (u y)) (bk i y) j := fun i hi y j hij hj =>
    (hbk i hi y j hij hj).1
  have hw : ∀ i, i ≤ n+1 → ∀ j, i ≤ j → j ≤ n+1 → ∃ w, Decays (q j) (2*k) d
      (D₁*(e i*ρ₁^(j-i))) w ∧ summed (q j) w = h.run Λ i (summed (q i) (z i)) (bi i) j :=
    fun i hi j hij hj => (hbi i hi j hij hj).1
  choose! g hg using hg
  choose! w hw using hw
  let M (i j : ℕ) : (I → ℝ) →ₗ[ℝ] I → ℝ := spanMap fun y => bk i y j
  let L (i j : ℕ) : (I → ℝ) →ₗ[ℝ] Hilbert (q j) :=
    spanMap fun y => h.run Λ i (Λ i (u y)) (bk i y) j
  refine ⟨M,L,bi,fun i j => h.run Λ i (summed (q i) (z i)) (bi i) j,fun i j y => g i y j,w,?_,?_,?_,
    ?_,?_,?_⟩
  · intro a ha y l
    change spanMap (fun j => bk (a+1) j (a+1+l+1)) (Pi.single y 1) = _
    rw [span_single]
    exact hrecord (a+1) ha y a rfl l
  · refine ⟨fun i hi x => ?_,fun i j hj hij x => ?_,fun i _ => h.run_start i _ _,fun i j hj hij => ?_⟩
    · let T : (I → ℝ) →ₗ[ℝ] Hilbert (q (i+1)) := (advance (h.homogeneous i) (h.reported i).entries_pos
        (h.push i hi)).toLinearMap ∘ₗ Λ i
      have h₁ : T x = ∑ y, x y • T (Pi.single y 1) := span_basis T x
      change spanMap (fun y => h.run Λ i (Λ i (u y)) (bk i y) (i+1)) x = _
      rw [span_apply]
      change _ = T x
      rw [h₁]
      refine sum_congr rfl fun y _ => ?_
      rw [h.run_step le_rfl,h.run_start,hbk₀ i (by omega) y,map_zero,sub_zero,h.next_eq hi]
      rfl
    · change spanMap (fun y => h.run Λ i (Λ i (u y)) (bk i y) (j+1)) x =
        advance (h.homogeneous j) (h.reported j).entries_pos (h.push j hj)
          (spanMap (fun y => h.run Λ i (Λ i (u y)) (bk i y) j) x-Λ j (spanMap (fun y => bk i y j) x))
      rw [span_apply,span_apply,span_apply,map_sum,← sum_sub_distrib,map_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [h.run_step hij.le,h.next_eq hj,map_smul,← smul_sub,map_smul]
    · rw [h.run_step hij,h.next_eq hj]
  · intro j hj i hij x
    obtain ⟨h₁,h₂⟩ := hg i (by omega) x j hij hj
    refine ⟨h₁.mono le_rfl le_rfl (mul_le_mul_of_nonneg_right hRD (pow_nonneg hρ.le _)),?_⟩
    rw [h₂]
    change _ = spanMap (fun y => h.run Λ i (Λ i (u y)) (bk i y) j) (Pi.single x 1)
    rw [span_single]
  · intro j hj i hij
    obtain ⟨h₁,h₂⟩ := hw i (by omega) j hij hj
    have h₃ := he i (by omega)
    refine ⟨h₁.mono le_rfl le_rfl ?_,h₂⟩
    exact mul_le_mul hD₁' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁.1.le hle₁ _) h₃.le)
      (mul_nonneg h₃.le (pow_nonneg hρ₁.1.le _)) hD.le
  · intro j hj i hij a
    have h₁ (y : I) : ‖a y • bk i y j‖ ≤ ‖a‖*(R*ρ^(j-i)) := by
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm a y) ((hbk i (by omega) y j hij hj.le).2 hj) (norm_nonneg _)
        (norm_nonneg _)
    change ‖spanMap (fun y => bk i y j) a‖ ≤ _
    rw [span_apply]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun y _ => h₁ y).trans ?_)
    rw [nsmul_eq_mul,card_univ]
    have h₂ := mul_le_mul_of_nonneg_right hIR (mul_nonneg (pow_nonneg hρ.le (j-i)) (norm_nonneg a))
    calc
      _ = Fintype.card I*R*(ρ^(j-i)*‖a‖) := by ring
      _ ≤ D*(ρ^(j-i)*‖a‖) := h₂
      _ = _ := (mul_assoc _ _ _).symm
  · intro j hj i hij
    have h₃ := he i (by omega)
    refine ((hbi i (by omega) j hij hj.le).2 hj).trans ?_
    exact mul_le_mul hD₁' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁.1.le hle₁ _) h₃.le)
      (mul_nonneg h₃.le (pow_nonneg hρ₁.1.le _)) hD.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
