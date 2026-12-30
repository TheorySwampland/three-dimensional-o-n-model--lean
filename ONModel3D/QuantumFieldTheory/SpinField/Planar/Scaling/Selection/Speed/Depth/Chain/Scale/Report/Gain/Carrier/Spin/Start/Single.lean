module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Every
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One bounded symmetric layer decays from its first level on. The
price of the levels before it enters the spin chain is a power of its
radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Real (exp)
open Feedback
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (one combine extent power width_extent)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2

/-- The number of cells and the lost decay of the first levels. -/
private theorem early {W ρ : ℝ} (hW : 1 ≤ W) (hρ : 0 < ρ) {N j r l : ℕ} (hN : ρ⁻¹ ≤ W^N)
    (hj : W^j ≤ 2*W*(1+r)) (hl : l ≤ j+1) :
    W^(3*l) ≤ ρ^l*(2*W^2*(1+r))^(3+N) := by
  have hT : W^l ≤ 2*W^2*(1+r) := by
    refine (pow_le_pow_right₀ hW hl).trans ?_
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right hj (zero_le_one.trans hW)).trans_eq (by ring)
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have h₁ : 1 ≤ ρ^l*(2*W^2*(1+r))^N := by
    have h₂ : (ρ⁻¹)^l ≤ (2*W^2*(1+r))^N := by
      refine (pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) hN l).trans ?_
      rw [← pow_mul,mul_comm N,pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hW₀.le _) hT N
    have h₃ := mul_le_mul_of_nonneg_left h₂ (pow_pos hρ l).le
    rwa [← mul_pow,mul_inv_cancel₀ hρ.ne',one_pow] at h₃
  have h₄ : W^(3*l) ≤ (2*W^2*(1+r))^3 := by
    rw [mul_comm,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hW₀.le _) hT 3
  have h₅ : 0 ≤ (2*W^2*(1+(r:ℝ)))^3 := by positivity
  calc
    _ ≤ (2*W^2*(1+r))^3*1 := by rw [mul_one]; exact h₄
    _ ≤ (2*W^2*(1+r))^3*(ρ^l*(2*W^2*(1+r))^N) := mul_le_mul_of_nonneg_left h₁ h₅
    _ = _ := by rw [pow_add]; ring

theorem Stage.single_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {m : ℕ}, 1 ≤ m → ∀ {C : ℝ}, 0 < C →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∃ A : ℕ, ∀ {B : Type} [Fintype B] [MeasurableSpace B]
      [MeasurableSingletonClass B] [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B}
      {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
      {q : ℕ → Letters B} {δ η : ℝ} {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E}
      {𝒱 : ℕ → Set (Ω → B → ℝ)} (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ a t : ℕ, a+t < n+1 → ∀ i ≥ 4, Tree.Visits ν (q a).toMeasure id
        (power (Terminal.rule h.interior) t) i δ) →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      ∀ {d : ℝ}, 0 < d → d ≤ d₀ → ∀ {a r : ℕ} {f : Word B r → ℝ} {e : ℝ}, 0 < e → (∀ y, |f y| ≤ e) →
      (∀ g y, f (carryWord β g r y) = f y) → ∫ w, f ((box r).restrict w) ∂(q a).toMeasure = 0 →
      ∃ b : ℕ → E, ∀ j, a ≤ j → j ≤ n+1 →
        (∃ w, Decays (q j) (2*k) d (D*(1+r)^A*exp (d*r)*e*ρ^(j-a)) w ∧
          summed (q j) w = h.run Λ a ((Hilbert.tests (q a)).expand (box r) f) b j) ∧
        (j < n+1 → ‖b j‖ ≤ D*(1+r)^A*exp (d*r)*e*ρ^(j-a)) := by
  obtain ⟨δ₁,hδ₁,hlayer⟩ := Stage.layer_uniform (E := E) hν hH hp
  obtain ⟨η₁,hη₁,htransport⟩ := transport hν
  refine ⟨min δ₁ η₁,lt_min hδ₁ hη₁,fun {m} hm {C} hC k hk κ hκ => ?_⟩
  obtain ⟨d₁,hd₁,D₁,hD₁,ρ₁,hρ₁,hlayer⟩ := hlayer m hC k hk κ hκ
  obtain ⟨c₁,hc₁,C₁,hC₁,htransport⟩ := htransport k hk
  let W : ℝ := width m
  have hW₃ : (3:ℝ) ≤ W := by
    have : 3 ≤ width m := by unfold width; omega
    exact Nat.ofNat_le_cast.mpr this
  have hW : 1 ≤ W := by linarith only [hW₃]
  let ρ := max ρ₁ (1/2)
  have hρ : 0 < ρ := lt_max_of_lt_left hρ₁.1
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ρ⁻¹ (show 1 < W by linarith only [hW₃])
  let R := (2*W^2)^(3+N)
  have hR : 1 ≤ R := one_le_pow₀ (by nlinarith only [hW₃])
  let D₀ := 1+C₁+2*D₁+2*C
  have hD₀ : 1 ≤ D₀ := by unfold D₀; linarith only [hC₁,hD₁,hC]
  refine ⟨min d₁ c₁,lt_min hd₁ hc₁,D₀*R,by positivity,ρ,⟨hρ,max_lt hρ₁.2 (by norm_num)⟩,3+N,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη hvis Λ hΛ d hd hd₀ a r f e he hf hinv hz
  let G := (Hilbert.tests (q a)).expand (box r) f
  obtain ⟨j₀,hr,hj₀⟩ := reach_core hm r
  have hr₁ : (1:ℝ) ≤ 1+r := by have : (0:ℝ) ≤ r := Nat.cast_nonneg _; linarith only [this]
  have hearly (l : ℕ) (hl : l ≤ j₀+1) : W^(3*l) ≤ ρ^l*(R*(1+r)^(3+N)) := by
    have h₁ := early hW hρ hN.le hj₀ hl
    rwa [mul_pow] at h₁
  have hexp : 1 ≤ exp (d*r) := Real.one_le_exp (by positivity)
  have hS : 0 < R*(1+(r:ℝ))^(3+N) := by positivity
  have hbig (Y x : ℝ) (hY : 0 ≤ Y) (hY' : Y ≤ D₀) (hx : 0 ≤ x) {l : ℕ}
      (hl : x ≤ ρ^l*(R*(1+r)^(3+N))) :
      Y*x*(exp (d*r)*e) ≤ D₀*R*(1+r)^(3+N)*exp (d*r)*e*ρ^l := by
    calc
      _ ≤ D₀*(ρ^l*(R*(1+r)^(3+N)))*(exp (d*r)*e) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hY' hl hx (zero_le_one.trans hD₀)) (by positivity)
      _ = _ := by ring
  have hpos (l : ℕ) : 0 ≤ D₀*R*(1+(r:ℝ))^(3+N)*exp (d*r)*e*ρ^l := by positivity
  have hcrude {b : ℕ → E} (l : ℕ) (hl : l ≤ j₀) (hln : a+l ≤ n+1) (hb : ∀ i < a+l, b i = 0) :
      ∃ w, Decays (q (a+l)) (2*k) d (D₀*R*(1+r)^(3+N)*exp (d*r)*e*ρ^l) w ∧
        summed (q (a+l)) w = h.run Λ a G b (a+l) := by
    cases l with
    | zero =>
      refine ⟨lone r f,(lone_decays he.le hf).mono le_rfl le_rfl ?_,?_⟩
      · have h₁ := hbig 1 1 zero_le_one hD₀ zero_le_one (l := 0) (by
          have := hearly 0 (Nat.zero_le _)
          rwa [mul_zero,pow_zero] at this)
        rwa [one_mul,one_mul] at h₁
      · change summed (q a) (lone r f) = h.run Λ a G b a
        rw [lone_summed,h.run_start]
    | succ t =>
      obtain ⟨g,hg,hg'⟩ := htransport (q := fun i => q (a+i)) (d := d) (f := lone r f) (t := t)
        h.interior (fun i => h.homogeneous (a+i)) (fun i => (h.reported (a+i)).entries_pos)
        (fun i hi => h.push (a+i) (by omega)) (hδ.trans (min_le_right _ _))
        (hvis a t (by omega)) hd (lone_decays he.le hf)
      refine ⟨g,hg.mono le_rfl ?_ ?_,?_⟩
      · refine le_min (hd₀.trans (min_le_right _ _)) ?_
        have h₁ : (2:ℝ) ≤ W^(t+1) := by
          have := one_le_pow₀ (n := t) hW
          rw [pow_succ]
          nlinarith only [this,hW₃]
        have h₂ := mul_le_mul_of_nonneg_left h₁ hd.le
        change d ≤ d*W^(t+1)/2
        linarith only [h₂]
      · refine le_trans (le_of_eq ?_) (hbig C₁ (W^(3*(t+1))) hC₁.le (by
          unfold D₀; linarith only [hD₁,hC]) (by positivity) (hearly (t+1) (by omega)))
        rfl
      · rw [hg']
        have h₁ := h.run_tower (Λ := Λ) (a := a) (k := t+1) hln G hb
        change _ = h.run Λ a G b (a+(t+1))
        rw [h₁]
        refine congrArg (fun F => advanceTower (q := fun i => q (a+i)) _ _ F (t+1) _) ?_
        exact lone_summed (q a) r f
  by_cases hactive : a+j₀ ≤ n
  · let F (w : Site → B) : ℝ := f ((box r).restrict w)
    have hF : DependsOn F (box r : Set Site) := fun w w' e => congrArg f (funext fun i =>
      e i.val (Finset.mem_coe.mpr i.property))
    obtain ⟨b,hb,hlater⟩ := hlayer h (hδ.trans (min_le_left _ _)) hη hΛ hactive hr he hF
      (fun w => hf _) (fun g w => by
        change f ((box r).restrict (carry β g w)) = f ((box r).restrict w)
        rw [restrict_carry,hinv]) (Meet.Terminal.evaluate_word (q a) (box r) f) hz
    refine ⟨b,fun j haj hjn => ?_⟩
    rcases Nat.lt_or_ge j (a+j₀+1) with hj | hj
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le haj
      rw [Nat.add_sub_cancel_left]
      refine ⟨hcrude l (by omega) hjn fun i hi => hb i (by omega),fun _ => ?_⟩
      rw [hb _ hj,norm_zero]
      exact hpos l
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
      have hidx : a+j₀+1+l = a+j₀+l+1 := by omega
      rw [hidx]
      have hexpo : a+j₀+l+1-a = j₀+1+l := by omega
      rw [hexpo]
      obtain ⟨h₁,h₂⟩ := hlater l (by omega)
      have hcard : ((box (extent m j₀)).card:ℝ) = W^(3*(j₀+1)) := by
        rw [box_card]
        have h₃ := width_extent m j₀
        unfold width at h₃
        rw [h₃,mul_comm 3,pow_mul]
        push_cast
        unfold W width
        push_cast
        ring
      have hpow (x : ℝ) (hx₀ : 0 ≤ x) (hx : x ≤ ρ) (Y : ℝ) (hY : 0 ≤ Y) (hY' : 2*Y ≤ D₀) :
          Y*((box (extent m j₀)).card*(2*e))*x^l ≤ D₀*R*(1+r)^(3+N)*exp (d*r)*e*ρ^(j₀+1+l) := by
        have h₄ := hbig (2*Y) (W^(3*(j₀+1))) (by positivity) hY' (by positivity) (hearly (j₀+1) le_rfl)
        have h₅ : 2*Y*W^(3*(j₀+1))*e ≤ 2*Y*W^(3*(j₀+1))*(exp (d*r)*e) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he.le hexp) (by positivity)
        rw [hcard]
        calc
          _ = 2*Y*W^(3*(j₀+1))*e*x^l := by ring
          _ ≤ D₀*R*(1+r)^(3+N)*exp (d*r)*e*ρ^(j₀+1)*ρ^l :=
            mul_le_mul (h₅.trans h₄) (pow_le_pow_left₀ hx₀ hx l) (pow_nonneg hx₀ l) (hpos _)
          _ = _ := by rw [pow_add]; ring
      refine ⟨⟨canon (h.reported (a+j₀+l+1)).entries_pos (h.run Λ a G b (a+j₀+l+1)),
        h₁.mono le_rfl (hd₀.trans (min_le_left _ _)) (hpow ρ₁ hρ₁.1.le (le_max_left _ _) D₁ hD₁.le (by
          unfold D₀; linarith only [hC₁,hC])),?_⟩,fun hj' => ?_⟩
      · exact (canon_hasSum (h.reported (a+j₀+l+1)).entries_pos _ hd₁ (by omega) h₁).tsum_eq
      · exact (h₂ (by omega)).trans (hpow (1/2) (by norm_num) (le_max_right _ _) C hC.le (by
          unfold D₀; linarith only [hC₁,hD₁]))
  · refine ⟨fun _ => 0,fun j haj hjn => ?_⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le haj
    rw [Nat.add_sub_cancel_left]
    refine ⟨hcrude l (by omega) hjn fun _ _ => rfl,fun _ => ?_⟩
    rw [norm_zero]
    exact hpos l

theorem Stage.single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) {m : ℕ} (hm : 1 ≤ m)
    {C : ℝ} (hC : 0 < C) : ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∃ A : ℕ, ∀ {B : Type} [Fintype B] [MeasurableSpace B]
      [MeasurableSingletonClass B] [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B}
      {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
      {q : ℕ → Letters B} {δ η : ℝ} {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E}
      {𝒱 : ℕ → Set (Ω → B → ℝ)} (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ a t : ℕ, a+t < n+1 → ∀ i ≥ 4, Tree.Visits ν (q a).toMeasure id
        (power (Terminal.rule h.interior) t) i δ) →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      ∀ {d : ℝ}, 0 < d → d ≤ d₀ → ∀ {a r : ℕ} {f : Word B r → ℝ} {e : ℝ}, 0 < e → (∀ y, |f y| ≤ e) →
      (∀ g y, f (carryWord β g r y) = f y) → ∫ w, f ((box r).restrict w) ∂(q a).toMeasure = 0 →
      ∃ b : ℕ → E, ∀ j, a ≤ j → j ≤ n+1 →
        (∃ w, Decays (q j) (2*k) d (D*(1+r)^A*exp (d*r)*e*ρ^(j-a)) w ∧
          summed (q j) w = h.run Λ a ((Hilbert.tests (q a)).expand (box r) f) b j) ∧
        (j < n+1 → ‖b j‖ ≤ D*(1+r)^A*exp (d*r)*e*ρ^(j-a)) := by
  obtain ⟨δ,hδ,h⟩ := Stage.single_uniform (E := E) hν hH hp
  exact ⟨δ,hδ,h hm hC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
