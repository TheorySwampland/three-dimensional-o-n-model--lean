module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Telescope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Modulo
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Along a finite history, small representatives of the relative
potentials control every tested feedback. They may grow slowly in time
and are only determined up to constants and translation differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset MeasureTheory NonGaussian Reference
open Meet.Reading (record)
open Real (log exp conjExponent)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Interior (Interval)

theorem tail_cost {ω C₀ : ℝ} (hω : 0 < ω) (hC₀ : 0 < C₀) (N₀ a : ℕ) :
    ∃ C > (0:ℝ), ∃ H₀ ≥ (1:ℝ), ∀ {y : ℝ}, 0 < y → y ≤ 1 → ∀ (s : ℕ) {t : ℝ}, 0 ≤ t →
      t ≤ C₀*(1-log y) → H₀*(1-log y) ≤ s →
      t*((1+(s:ℝ))^3*exp (-(ω*s))*(1+y^(-(N₀:ℝ)))*y^(-(a:ℝ))) ≤ C*y^2 := by
  let D := ((4:ℕ).factorial:ℝ)/(ω/2)^4*exp (ω/2)
  let M : ℕ := N₀+a+2
  refine ⟨2*C₀*D,by positivity,max 1 (2*M/ω),le_max_left _ _,?_⟩
  intro y hy hy' s t ht ht' hs
  have hl : 0 ≤ -log y := neg_nonneg.mpr (Real.log_nonpos hy.le hy')
  have hL : 0 ≤ 1-log y := by linarith only [hl]
  have hs₀ : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have h₁ : 1-log y ≤ s :=
    (le_mul_of_one_le_left hL (le_max_left _ _)).trans hs
  have h₂ : (M:ℝ)*(1-log y) ≤ ω/2*s := by
    have := (mul_le_mul_of_nonneg_right (le_max_right 1 (2*(M:ℝ)/ω)) hL).trans hs
    rw [div_mul_eq_mul_div,div_le_iff₀ hω] at this
    linarith only [this]
  have h₃ : exp (-(ω/2*s)) ≤ y^M := by
    rw [← Real.exp_log (pow_pos hy M),Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    linarith only [h₂,Nat.cast_nonneg (α := ℝ) M]
  have h₄ : (1+(s:ℝ))^4*exp (-(ω*s)) ≤ D*exp (-(ω/2*s)) := by
    have := polynomial_exp 4 (b := ω/2) (by positivity) hs₀
    rwa [show 2*(ω/2)*(s:ℝ) = ω*s by ring] at this
  have h₅ : t ≤ C₀*(1+(s:ℝ)) := ht'.trans (mul_le_mul_of_nonneg_left
    (h₁.trans (le_add_of_nonneg_left zero_le_one)) hC₀.le)
  have h₆ : 1+y^(-(N₀:ℝ)) ≤ 2*y^(-(N₀:ℝ)) := by
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy'
      (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) N₀))
    linarith only [this]
  have h₇ : y^M*y^(-(N₀:ℝ))*y^(-(a:ℝ)) = y^2 := by
    rw [← Real.rpow_natCast y M,← Real.rpow_add hy,← Real.rpow_add hy,← Real.rpow_natCast y 2]
    congr 1
    unfold M
    push_cast
    ring
  have hz : 0 ≤ y^(-(N₀:ℝ)) := by positivity
  have hz' : 0 ≤ y^(-(a:ℝ)) := by positivity
  calc
    _ ≤ (C₀*(1+(s:ℝ)))*((1+(s:ℝ))^3*exp (-(ω*s))*(2*y^(-(N₀:ℝ)))*y^(-(a:ℝ))) :=
      mul_le_mul h₅ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₆ (by positivity)) hz')
        (by positivity) (by positivity)
    _ = 2*C₀*((1+(s:ℝ))^4*exp (-(ω*s)))*y^(-(N₀:ℝ))*y^(-(a:ℝ)) := by ring
    _ ≤ 2*C₀*(D*y^M)*y^(-(N₀:ℝ))*y^(-(a:ℝ)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (h₄.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))) (by positivity)) hz) hz'
    _ = 2*C₀*D*(y^M*y^(-(N₀:ℝ))*y^(-(a:ℝ))) := by ring
    _ = _ := by rw [h₇]

/-- Local representatives of a finite sequence of potentials. The size
of the representatives is measured in the law of their own layer. -/
def Represented {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → Letters A} (hQ : ∀ i, Homogeneous (q i)) (k m : ℕ) (d D : ℝ) (t : ℕ) (γ S : ℝ)
    (v : ℕ → ∀ l, Word A l → ℝ) : Prop :=
  ∀ i < t, Decays (q i) (2*k) d D (v i) ∧ ∃ w : ∀ l, Word A l → ℝ,
    Decays (q i) (2*k) d D w ∧ Modulo (hQ i) k m d D (v i) w ∧
    ∀ M : ℕ, ∑ l ∈ range M, (1+(l:ℝ))^3*layer_size (q i) (2*k) w l ≤ S*exp (γ*i)

theorem tested {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ γ > (0:ℝ), ∀ d₀ > (0:ℝ), ∀ r m N₀ a₀ : ℕ,
    ∀ C₀ > (0:ℝ), ∃ C > (0:ℝ), ∃ H₀ ≥ (1:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {t j a : ℕ} {K : Channel (width r) A} {p q : ℕ → Letters A} {κ ε d y : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (I : Interval ν hc κ ε L₀ t j a d p q),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η → 0 < y → y ≤ 1 → (t:ℝ) ≤ C₀*(1-log y) →
      ∀ (s : ℕ → ℕ) (h : ∀ N, N ≤ s N), (∀ N : ℕ, H₀*(1+(N:ℝ)+(1-log y)) ≤ s N) →
      ∀ (hQ : ∀ i, Homogeneous (q i)) {f g : ℕ → ∀ l, Word A l → ℝ} {S : ℝ}, 0 ≤ S →
      Represented hQ k m d₀ (y^(-(a₀:ℝ))) t γ S
        (fun i => Relative.variation (p i) (q i) (f i) (g i)) →
      Relative.Tested hc hκ I.right p f g k N₀ 4 t y (C*(S+y^2)) s h := by
  obtain ⟨η₁,hη₁,L₁,hE⟩ := energy_bound hν
  obtain ⟨η₂,hη₂,L₂,hM⟩ := modulo hν
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,max L₁ L₂,fun k hk => ?_⟩
  obtain ⟨ω,hω,hE⟩ := hE k hk
  refine ⟨ω/2,by positivity,?_⟩
  intro d₀ hd₀ r m N₀ a₀ C₀ hC₀
  obtain ⟨C₁,hC₁,hE⟩ := hE r
  obtain ⟨C₂,hC₂,ω₂,hω₂,hM⟩ := hM k hk d₀ hd₀ r m
  obtain ⟨C₃,hC₃,H₁,hH₁,hcost⟩ := tail_cost hω₂ hC₀ N₀ a₀
  let G := (1-exp (-(ω/2)))⁻¹
  have hρ : exp (-(ω/2)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith only [hω])
  have hG : 0 < G := inv_pos.mpr (sub_pos.mpr hρ)
  refine ⟨C₁*G+C₂*C₃,by positivity,max H₁ (max 80 (2*C₀)),hH₁.trans (le_max_left _ _),?_⟩
  intro A _ _ _ _ t j a K p q κ ε d y hc hκ I ho hr hε hy hy' ht s h hlow hQ f g S hS hrep N u hu hu'
  have hlow₁ {L : ℕ} (hL : L ≤ max L₁ L₂) : Interval ν hc κ ε L t j a d p q := by
    obtain ⟨⟨L',hL',P⟩,hv⟩ := I.initial
    exact ⟨I.left,I.right,I.step,I.small,⟨⟨L',hL.trans hL',P⟩,hv⟩,I.visits⟩
  have hl : 0 ≤ -log y := neg_nonneg.mpr (Real.log_nonpos hy.le hy')
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hbase : 0 ≤ 1+(N:ℝ)+(1-log y) := by linarith only [hl,hN]
  have hs := hlow N
  have hs₁ : 80*(1+(N:ℝ)+(1-log y)) ≤ s N := (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hbase).trans hs
  have hs₂ : 2*C₀*(1+(N:ℝ)+(1-log y)) ≤ s N := (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) hbase).trans hs
  have hs₃ : H₁*(1-log y) ≤ s N := by
    refine (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hH₁)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hbase).trans hs)
    linarith only [hN]
  have h16 : 16*N ≤ s N := by
    have : (16*N:ℝ) ≤ s N := by linarith only [hs₁,hl,hN]
    exact_mod_cast this
  have h80 : 80 ≤ s N := by
    have : (80:ℝ) ≤ s N := by linarith only [hs₁,hl,hN]
    exact_mod_cast this
  have h2t : 2*t ≤ s N := by
    have h₀ := mul_le_mul_of_nonneg_left (show 1-log y ≤ 1+(N:ℝ)+(1-log y) by linarith only [hN])
      hC₀.le
    have : (2*t:ℝ) ≤ s N := by linarith only [ht,h₀,hs₂]
    exact_mod_cast this
  let T := y^(-(N₀:ℝ))
  let D := y^(-(a₀:ℝ))
  have hT : 0 ≤ T := by unfold T; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  let e := C₂*(1+(s N:ℝ))^3*exp (-(ω₂*(s N)))*(1+T)*D
  have hstep (i : ℕ) (hi : i ∈ range t) :
      |Gain.Interior.pairing hc (Meet.Reading.positive (I.right i) hκ) (s N)
        (Spatial.clipped hc hκ I.right (h N) u i) (Relative.energies p q f g r (s N) i)| ≤
        C₁*(1+(N:ℝ))^4*S*exp (-(ω/2))^i+e := by
    have hit := mem_range.mp hi
    obtain ⟨hv,w,hw,hmod,hsize⟩ := hrep i hit
    have h₁ := hE hc hκ (hlow₁ (le_max_left _ _)) (h N) u ho hr (hε.trans (min_le_left _ _)) hit
      (by omega) (by omega) (by omega) hu (hQ i) w
    have h₂ := hM hc hκ (hlow₁ (le_max_right _ _)) (h N) u ho hr (hε.trans (min_le_right _ _)) hit
      h16 (by omega) h80 hu hT hu' hD (hQ i) hv hw hmod
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (hsize _) (by positivity))
    have h₄ : exp (-(ω*i))*exp (ω/2*i) = exp (-(ω/2))^i := by
      rw [← Real.exp_add,← Real.exp_natCast_mul]
      congr 1
      ring
    have h₅ := (abs_sub_abs_le_abs_sub _ _).trans h₂
    calc
      _ ≤ C₁*(1+(N:ℝ))^4*exp (-(ω*i))*(S*exp (ω/2*i))+e := by
        have := sub_le_iff_le_add.mp h₅
        exact this.trans ((add_comm _ _).trans_le (add_le_add h₃ le_rfl))
      _ = C₁*(1+(N:ℝ))^4*S*(exp (-(ω*i))*exp (ω/2*i))+e := by ring
      _ = _ := by rw [h₄]
  have hgeom : ∑ i ∈ range t, exp (-(ω/2))^i ≤ G :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hρ).sum_le_tsum _
      fun _ _ => by positivity).trans_eq (tsum_geometric_of_lt_one (Real.exp_pos _).le hρ)
  have hpay : t*e ≤ C₂*C₃*y^2 := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
      (hcost hy hy' (s N) (Nat.cast_nonneg t) ht hs₃) hC₂.le).trans_eq (mul_assoc _ _ _).symm)
    unfold e T D
    ring
  have hx : 1 ≤ (1+(N:ℝ))^4 := one_le_pow₀ (le_add_of_nonneg_right hN)
  unfold Gain.Interior.series
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hstep).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  calc
    _ ≤ C₁*(1+(N:ℝ))^4*S*G+C₂*C₃*y^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity)) hpay
    _ ≤ (1+(N:ℝ))^4*(C₁*G*S)+(1+(N:ℝ))^4*(C₂*C₃*y^2) :=
      add_le_add (le_of_eq (by ring)) (le_mul_of_one_le_left (by positivity) hx)
    _ ≤ _ := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h₁ : 0 ≤ C₁*G*y^2 := by positivity
      have h₂ : 0 ≤ C₂*C₃*S := by positivity
      linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
end
