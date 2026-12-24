module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Place

/-! The lowest layer in the units of the record scale. The sites are arbitrary, and the price of the
direct pairing is the inverse amplitude, which a power of the relative number of the sites pays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (Pristine points block)
open Relative.Probe (base)
open Qualification (amplitude amplitude_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial axial_pos axial_antitone betaChi_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

/-- The part of the lowest layer which does not come from the event of many sites. -/
def bedRate (ν : ProbabilityMeasure (SpinConfiguration 2)) (v m s : ℕ) (β ε c x : ℝ) : ℝ :=
  ε + (ε^(m+1))⁻¹ * (((2:ℝ)^s)^(3*(m+2)) * ((2:ℝ)^v)^12 * (amplitude ν (2^v))⁻¹ * x^(m+1) + ((2:ℝ)^s)^(-β)) + c⁻¹

/-- The lowest layer for any terminal weight whose separated tuples have a price without pads. -/
theorem bed_end (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) (β : ℝ) (m : ℕ) {D : ℕ} {C : ℝ} (hD : 0 < D) (hC : 0 < C) : ∃ d : ℕ,
      ∀ l φ, Windows l ρ → Window φ ρ → ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Arrival) (v s n : ℕ) (h : S.Ready M v), Pristine ν S.q (S.panel v) →
        Record ν p A v → s + 2 ≤ v → d ≤ s →
        ∀ P : (↥S.box → ℝ) → Set ↥S.box, Seen P → (∀ r, ∀ x ∈ P r, x ∈ ball S v ρ) →
          ∀ ε c : ℝ, 0 < ε → 0 < c → ∀ (σ τ : ↥S.box → ℝ≥0∞) (Pool : Set ↥S.box) (lam : ↥S.box → ℝ)
          (I : ℝ≥0∞), 0 ≤ lam → (∀ b, τ b ≠ 0 → Paired ν (m+2) D C S.q Pool b (2^(v-s)) (lam b)) →
          (∀ r, ∀ x ∈ P r, x ∈ Pool) →
          (∑ b, τ b * ENNReal.ofReal (lam b)) * inflow S v σ ≤
            ENNReal.ofReal (B * (((2:ℝ)^v)^12 * ((2:ℝ)^v)^3)) * I →
          load S.graph σ (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞)) τ S.q ≤
            ENNReal.ofReal B * I →
          final S.graph σ (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞)) τ
            (fun s => lag ((medium hν v S h.intact.nonneg).mark φ) S.q s *
              lag ((medium hν v S h.intact.nonneg).mark φ) S.q s) S.q ≤ ENNReal.ofReal B * I →
          (∀ i u, i + u = v → final S.graph σ
            (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞)) τ
              (crossing S.q (ball S v ρ) (base S.o v) i (5+u) m) S.q ≤ ENNReal.ofReal
                (B * (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β)) * I) →
          part S.graph σ (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
            ((medium hν v S h.intact.nonneg).mark φ) τ P S.q ≤
            ENNReal.ofReal (K * bedRate ν v m s β ε c (n/((2:ℝ)^v)^3)) * I +
              ENNReal.ofReal c * mass S.graph σ
                (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
                  (fun u r => crowd P n r * leg S.graph τ u r) S.q := by
  classical
  obtain ⟨d,hd⟩ : ∃ d : ℕ, D + 2 ≤ 2^d := ⟨D+2,Nat.lt_two_pow_self.le⟩
  refine ⟨d,fun l φ hl hφ B₀ hB₀ => ?_⟩
  obtain ⟨F,hF,hFφ⟩ := Window.bounded hφ
  obtain ⟨K₁,hK₁,hk₁⟩ := tide_leg (p := p) (A := A) hν hp hp' hM hρ hA hl
  let G₀ : ℝ := axial ν 1
  have hG₀ : 0 < G₀ := axial_pos hν _
  let Q : ℝ := K₁ * F^(m+2) * C * (4608*A)^(m+1) * G₀ * ((m:ℝ)+2)
  let E : ℝ := F^(m+2) * ((2:ℝ)^d)^β
  have hQ : 0 ≤ Q := by positivity
  have hE : 0 ≤ E := by positivity
  refine ⟨B₀*(1+Q+E),by positivity,fun S v s n h hpr hr hs hds P hP hball ε c hε hc σ τ
    Pool lam I hlam hT hPool hE₁ hE₂ hE₃ hE₄ => ?_⟩
  have hq := h.intact.nonneg
  have hb := amplitude_pos hν (2^v)
  set N : ℝ := ((2:ℝ)^v)^3
  set b := amplitude ν (2^v)
  have hN : 0 < N := by positivity
  set L : List (↥S.box → ℝ≥0∞) := l.map (medium hν v S hq).mark
  set J₀ := inflow S v σ
  set Λ₀ := ∑ b, τ b * ENNReal.ofReal (lam b)
  set g := S.graph
  set l' := 2^(v-s)
  have hic' : D*l' + 2*l' ≤ 2^(v-(s-d)) := by
    rw [← add_mul,show v-(s-d) = d+(v-s) by omega,pow_add]
    exact Nat.mul_le_mul_right _ hd
  have hblock (y : ↥S.box) (hy : y ∈ ball S v ρ) :
      y.val ∈ block (base S.o v) (v-(s-d)+(5+(s-d))) := by
    have h₁ := (Relative.Probe.points_in (S.panel v)).mpr (ball_panel hρ S v hy)
    rw [panel_points h hM] at h₁
    rwa [show v-(s-d)+(5+(s-d)) = 5+v by omega]
  have hω : 0 ≤ F/(N*b) := by positivity
  set X := crossing S.q (ball S v ρ) (base S.o v) (v-(s-d)) (5+(s-d)) m
  have hXm : Measurable X := measurable_crossing _ _ _ _ _ _
  set y₀ := bareCoef ν C (F/(N*b)) m n l'
  let Φ : ↥S.box → Reading ↥S.box := fun u r => (Λ₀ * ENNReal.ofReal y₀) *
    leg g (Adaptive.onPanel S v) u r + ENNReal.ofReal ((F/(N*b))^(m+2)) * (stop g τ (fun s => X s * Z g s) u r / Z g r)
  have hm₁ (u : ↥S.box) : Measurable fun r =>
      (Λ₀ * ENNReal.ofReal y₀) * leg g (Adaptive.onPanel S v) u r := (measurable_leg g _ u).const_mul _
  have hm₂ (u : ↥S.box) : Measurable fun r => stop g τ (fun s => X s * Z g s) u r / Z g r :=
    measurable_stop_div g _ (hXm.mul (measurable_Z g)) u
  have hΦ (u : ↥S.box) : Measurable (Φ u) := (hm₁ u).add ((hm₂ u).const_mul _)
  have hpt (u : ↥S.box) (r : ↥S.box → ℝ) (hr₀ : 0 ≤ r) (hrq : r ≤ S.q) (hn : count P r ≤ n) :
      ∑ b', τ b' * ENNReal.ofReal (∑ t : Fin (m+2) → ↥S.box,
        (∏ k, (P r).indicator (fun y => φ (place v S.o y.val)/(N*b)) (t k)) *
          ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law g r u b') ≤ Φ u r := by
    refine (bare hν m hD hC (P := P r) (Ball := ball S v ρ) (u := u) (τ := τ) (ω := F/(N*b))
      (l := l') (n := n) (ic := v-(s-d)) (nc := 5+(s-d)) (o := base S.o v) hlam hT (hPool r) hr₀ hrq h.intact.upper
      (by positivity) (fun y => div_nonneg (hφ.nonneg _) (by positivity)) hω
      (fun y => div_le_div_of_nonneg_right (hFφ _) (by positivity)) (hball r) hn hic' hblock).trans ?_
    refine add_le_add ?_ (mul_le_mul' le_rfl (le_of_eq (law_stop g hXm τ u r)))
    rw [mul_assoc]
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
    rw [leg,← onSet_panel,onSet_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (ball_panel hρ S v) fun _ _ _ => zero_le
  have hmain := piece g (σ := σ) (l := L) hq h.intact.upper hP n
    (φ := fun y => φ (place v S.o y.val)/(N*b)) (fun y => div_nonneg (hφ.nonneg _) (by positivity))
    hε (show 1 ≤ m+2 by omega) hΦ hpt (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  rw [show m+2-1 = m+1 by omega] at hmain
  have eΦ : mass g σ L Φ S.q = (Λ₀ * ENNReal.ofReal y₀) * load g σ L (Adaptive.onPanel S v) S.q +
      ENNReal.ofReal ((F/(N*b))^(m+2)) * final g σ L τ X S.q := by
    simp only [Φ]
    rw [mass_add g hm₁,mass_scale g (measurable_leg g (Adaptive.onPanel S v)),mass_scale g hm₂,mass_stop g]
    rfl
  rw [eΦ] at hmain
  refine hmain.trans ?_
  have g₁ := hk₁ S v h hpr hr σ
  have g₂ := hE₄ (v-(s-d)) (s-d) (by omega)
  set x : ℝ := (n:ℝ)/N
  set Y : ℝ := ((2:ℝ)^s)^(3*(m+2))
  have hx : 0 ≤ x := by positivity
  have hY₁ : (1:ℝ) ≤ 2^s := one_le_pow₀ one_le_two
  have r₁ : B₀*(((2:ℝ)^v)^12*N)*(y₀*K₁) ≤ B₀*(Q * (Y * ((2:ℝ)^v)^12 * b⁻¹ * x^(m+1))) := by
    have hl' : l'/4 = 2^(v-s-2) := by
      simp only [l']
      rw [show v-s = (v-s-2)+2 by omega,pow_add]
      simp
    have a₁ : 72 * amplitude ν (l'/4) ≤ 4608*A*((2:ℝ)^s)^3*b := by
      have := (amplitude_width (ν := ν) (ρ := p) (v-s-2)).trans
        (hr.width_cube hν hp'.le (t := s+2) (by omega))
      rw [hl']
      calc _ ≤ 72 * (A*((2:ℝ)^(s+2))^3*b) := mul_le_mul_of_nonneg_left this (by norm_num)
        _ = _ := by rw [pow_add]; ring
    have a₀ : 0 ≤ 72 * amplitude ν (l'/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have a₂ : axial ν l' ≤ G₀ := axial_antitone hν Nat.one_le_two_pow
    have a₃ := pow_le_pow_left₀ a₀ a₁ (m+1)
    have a₄ : ((2:ℝ)^s)^(3*(m+1)) ≤ Y := pow_le_pow_right₀ hY₁ (by omega)
    have a₅ : y₀ ≤ (F/(N*b))^(m+2) * (C * ((4608*A)^(m+1) * Y * b^(m+1)) * G₀) *
        (((m:ℝ)+2) * (n:ℝ)^(m+1)) := by
      simp only [y₀]
      rw [bareCoef]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left (a₃.trans ?_) hC.le) a₂ (axial_pos hν _).le (by positivity)) (by positivity))
        (by positivity)
      calc (4608*A*((2:ℝ)^s)^3*b)^(m+1) = (4608*A)^(m+1) * ((2:ℝ)^s)^(3*(m+1)) * b^(m+1) := by
            rw [mul_pow,mul_pow,pow_mul]
        _ ≤ _ := by gcongr
    calc _ ≤ B₀*(((2:ℝ)^v)^12*N)*((F/(N*b))^(m+2) * (C * ((4608*A)^(m+1) * Y * b^(m+1)) * G₀) *
          (((m:ℝ)+2) * (n:ℝ)^(m+1))*K₁) := by gcongr
      _ = _ := by
        simp only [Q,x,div_pow]
        field_simp
        ring
  have r₃ : (F/(N*b))^(m+2) * (B₀*(N*b)^(m+2)*((2:ℝ)^(s-d))^(-β)) = B₀*(E * ((2:ℝ)^s)^(-β)) := by
    have e₁ : ((2:ℝ)^(s-d))^(-β) = ((2:ℝ)^d)^β * ((2:ℝ)^s)^(-β) := by
      have : (2:ℝ)^s = 2^(s-d) * 2^d := by rw [← pow_add]; congr 1; omega
      rw [this,Real.mul_rpow (by positivity) (by positivity),mul_left_comm,
        ← Real.rpow_add (by positivity),add_neg_cancel,Real.rpow_zero,mul_one]
    rw [e₁,div_pow]
    simp only [E]
    field_simp
  have hy₀ : 0 ≤ y₀ := by
    have := (axial_pos hν l').le
    have : 0 ≤ 72 * amplitude ν (l'/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    simp only [y₀,bareCoef]
    positivity
  have q₁ : ENNReal.ofReal ε * load g σ L τ S.q ≤ ENNReal.ofReal (B₀*ε) * I := by
    rw [mul_comm B₀,ENNReal.ofReal_mul hε.le,mul_assoc]
    exact mul_le_mul' le_rfl hE₂
  have q₂ : (Λ₀ * ENNReal.ofReal y₀) * load g σ L (Adaptive.onPanel S v) S.q ≤
      ENNReal.ofReal (B₀*(Q * (Y * ((2:ℝ)^v)^12 * b⁻¹ * x^(m+1)))) * I := by
    calc _ ≤ (Λ₀ * ENNReal.ofReal y₀) * (ENNReal.ofReal K₁ * J₀) := mul_le_mul' le_rfl g₁
      _ = ENNReal.ofReal (y₀*K₁) * (Λ₀ * J₀) := by rw [ENNReal.ofReal_mul hy₀]; ring
      _ ≤ ENNReal.ofReal (y₀*K₁) * (ENNReal.ofReal (B₀*(((2:ℝ)^v)^12*N)) * I) := mul_le_mul' le_rfl hE₁
      _ = ENNReal.ofReal (B₀*(((2:ℝ)^v)^12*N)*(y₀*K₁)) * I := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_comm (y₀*K₁)]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal r₁) le_rfl
  have q₃ : ENNReal.ofReal ((F/(N*b))^(m+2)) * final g σ L τ X S.q ≤
      ENNReal.ofReal (B₀*(E * ((2:ℝ)^s)^(-β))) * I := by
    rw [← r₃,ENNReal.ofReal_mul (by positivity),mul_assoc]
    exact mul_le_mul' le_rfl g₂
  have q₄ : (ENNReal.ofReal c)⁻¹ * final g σ L τ
      (fun s => lag ((medium hν v S hq).mark φ) S.q s * lag ((medium hν v S hq).mark φ) S.q s) S.q ≤
      ENNReal.ofReal (B₀*c⁻¹) * I := by
    rw [mul_comm B₀,ENNReal.ofReal_mul (by positivity),mul_assoc,ENNReal.ofReal_inv_of_pos hc]
    exact mul_le_mul' le_rfl hE₃
  have hz : 0 ≤ (ε^(m+1))⁻¹ := by positivity
  have hY : 0 ≤ Y * ((2:ℝ)^v)^12 * b⁻¹ * x^(m+1) := by positivity
  have hs₀ : 0 ≤ ((2:ℝ)^s)^(-β) := by positivity
  refine (add_le_add (add_le_add q₁ (mul_le_mul' le_rfl (add_le_add q₂ q₃)))
    (add_le_add le_rfl q₄)).trans ?_
  rw [← add_mul,← mul_assoc,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hz,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    add_comm (ENNReal.ofReal c * _),← add_assoc,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
  unfold bedRate
  have w₁ : 0 ≤ B₀*(Q+E)*ε := by positivity
  have w₂ : 0 ≤ B₀*(1+E)*((ε^(m+1))⁻¹*(Y * ((2:ℝ)^v)^12 * b⁻¹ * x^(m+1))) := by positivity
  have w₃ : 0 ≤ B₀*(1+Q)*((ε^(m+1))⁻¹*((2:ℝ)^s)^(-β)) := by positivity
  have w₄ : 0 ≤ B₀*(Q+E)*c⁻¹ := by positivity
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
