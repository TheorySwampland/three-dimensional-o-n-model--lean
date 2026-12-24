module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Place

/-! One layer in the units of the record scale. The marks on at most n sound sites cost the scale of
the linearisation, a power of the ratio of the scales times a high power of the relative number of
the sites, a small power for the tuples which are not separated, and the event of more sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (Pristine points block)
open Relative.Probe (base lifted_points)
open Qualification (amplitude amplitude_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

/-- The part of one layer which does not come from the event of many sites. -/
def rate (m t s : ℕ) (β ε c x : ℝ) : ℝ :=
  ε + (ε^(m+1))⁻¹ * (((2:ℝ)^s)^(3*(m+2)) * ((2:ℝ)^t)^24 * (x^(m+1) + x^m) + ((2:ℝ)^s)^(-β)) + c⁻¹

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q : I → ℝ} {σ τ τ' : I → ℝ≥0∞} {L : List (I → ℝ≥0∞)}

/-- The total of a function of the final radii is monotone and linear in the terminal weight. -/
theorem final_end (hq : 0 ≤ q) {X : Reading I} (hX : Measurable X) {B : ℝ≥0∞} (h : ∀ y, τ' y ≤ B * τ y) :
    final g σ L τ' X q ≤ B * final g σ L τ X q := by
  have hF := hX.mul (measurable_Z g)
  rw [← mass_stop g,← mass_stop g,
    ← mass_scale g (fun u => measurable_stop_div g τ (F := fun s => X s * Z g s) hF u)]
  refine mass_mono g hq fun u r _ _ => ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  simp only [stop,hop,Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => (mul_le_mul' (h y) le_rfl).trans_eq (mul_assoc ..)
end

/-- One layer for any terminal weight whose separated tuples have a price. The number E bounds the
price against the inflow of the start, and the readings of the whole path. -/
theorem rung_end (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) (β : ℝ) (m : ℕ) {D : ℕ} {C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ d : ℕ, ∀ l φ, Windows l ρ → Window φ ρ → ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Arrival) (v j t s n : ℕ) (h : S.Ready M v), Pristine ν S.q (S.panel v) →
        Record ν p A v → j + t = v → 4 ≤ t → s + 2 ≤ t → d ≤ s → 2*(2:ℝ)^j < (16-ρ)*2^v → 1 ≤ n →
        ∀ P : (↥S.box → ℝ) → Set ↥S.box, Seen P →
          (∀ r, 0 ≤ r → r ≤ S.q → ∀ x ∈ P r, x ∈ ball S v ρ ∧ x ∈ sound S j r) →
          ∀ ε c : ℝ, 0 < ε → 0 < c → ∀ (σ τ : ↥S.box → ℝ≥0∞) (Pool : Set ↥S.box) (lam : ↥S.box → ℝ)
          (I : ℝ≥0∞), 0 ≤ lam → (∀ b, τ b ≠ 0 → Priced ν p (m+2) D C h.intact.origin S.q Pool b
            (2^(j+t-s)) j (lam b)) → (∀ r, ∀ x ∈ P r, x ∈ Pool) →
          (∑ b, τ b * ENNReal.ofReal (lam b)) * inflow S v σ ≤
            ENNReal.ofReal (B * (((2:ℝ)^t)^12 * ((2:ℝ)^v)^3)) * I →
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
            ENNReal.ofReal (K * rate m t s β ε c (n/((2:ℝ)^v)^3)) * I +
              ENNReal.ofReal c * mass S.graph σ
                (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
                  (fun u r => crowd P n r * leg S.graph τ u r) S.q := by
  obtain ⟨β',_,hcell⟩ := tide_cell (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨C',hC',hst⟩ := stage hν hp hp' m
  obtain ⟨d,hd⟩ : ∃ d : ℕ, D + 2 ≤ 2^d := ⟨D+2,Nat.lt_two_pow_self.le⟩
  refine ⟨d,fun l φ hl hφ B₀ hB₀ => ?_⟩
  obtain ⟨F,hF,hFφ⟩ := Window.bounded hφ
  obtain ⟨K₁,hK₁,hk₁⟩ := tide_leg (p := p) (A := A) hν hp hp' hM hρ hA hl
  obtain ⟨K₂,hK₂,hk₂⟩ := hcell l hl m
  obtain ⟨K₃,hK₃,hk₃⟩ := tide_ball (p := p) (A := A) hν hp hp' hM hρ hA hl
  let T₁ : ℝ := (4*F)^(m+2) * (C * (4608*A)^(m+1) * (C*A^2 + 4608*A + A^2))
  let T₂ : ℝ := ((m:ℝ)+2)^2 * (4 + (16*C' + 864*A + 256)/C * A^2)
  have hT₁ : 0 ≤ T₁ := by positivity
  have hT₂ : 0 ≤ T₂ := by positivity
  let Q : ℝ := (K₁+K₂+K₃) * T₁ * T₂
  let E : ℝ := F^(m+2) * ((2:ℝ)^d)^β
  have hQ : 0 ≤ Q := by positivity
  have hE : 0 ≤ E := by positivity
  refine ⟨B₀*(1+Q+E),by positivity,fun S v j t s n h hpr hr hjt h4 hs hds hin hn P hP hgood ε c hε hc σ τ
    Pool lam I hlam hT hPool hE₁ hE₂ hE₃ hE₄ => ?_⟩
  have hq := h.intact.nonneg
  have hb := amplitude_pos hν (2^v)
  set N : ℝ := ((2:ℝ)^v)^3
  set b := amplitude ν (2^v)
  have hN : 0 < N := by positivity
  set L : List (↥S.box → ℝ≥0∞) := l.map (medium hν v S hq).mark
  have hR := ringFloor_pos hν j
  have hpts : points (S.panel v) = Relative.Probe.frame S.o v := lifted_points (frame_box h hM)
  have hblock (i u : ℕ) (hiu : i + u = v) (y : ↥S.box) (hy : y ∈ ball S v ρ) :
      y.val ∈ block (base S.o v) (i+(5+u)) := by
    have h₁ := (Relative.Probe.points_in (S.panel v)).mpr (ball_panel hρ S v hy)
    rw [panel_points h hM] at h₁
    rwa [show i+(5+u) = 5+v by omega]
  have hcn : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hic : 2*2^j + 1 ≤ 2^(j+2) := by
    have := Nat.one_le_two_pow (n := j)
    rw [pow_add]; omega
  have hic' : D*2^(j+t-s) + 2*2^(j+t-s) ≤ 2^(v-(s-d)) := by
    rw [← add_mul,show v-(s-d) = d+(j+t-s) by omega,pow_add]
    exact Nat.mul_le_mul_right _ hd
  have hmain := hst hD hC h.intact.origin (Pool := Pool) (lam := lam) (σ := σ) (τ := τ) (l := L) (P := P)
    (Ball := ball S v ρ) (Pn := S.panel v) (φ := fun y => φ (place v S.o y.val)/(N*b)) (ω := F/(N*b))
    (R := ringFloor ν j) (ε := ε) (ℓ := 2^(j+t-s)) (j := j) (n := n) (ic := j+2) (nc := 5+(t-2))
    (ic' := v-(s-d)) (nc' := 5+(s-d)) (o := base S.o v) (c := ENNReal.ofReal c)
    hlam hT hPool hq h.intact.upper hP (by positivity) hR (fun y => div_nonneg (hφ.nonneg _) (by positivity))
    (by positivity) (fun y => div_le_div_of_nonneg_right (hFφ _) (by positivity)) hε
    (fun r hr₀ hrq => sound_pads hν h hM hρ hpr hin (hgood r hr₀ hrq)) (ball_panel hρ S v)
    (fun x hx => ring_panel hin hx) (fun y hy => by rw [hpts]; exact axis_frame hin hy) hic
    (hblock (j+2) (t-2) (by omega)) hic' (hblock (v-(s-d)) (s-d) (by omega)) hcn ENNReal.ofReal_ne_top
  rw [onSet_panel] at hmain
  refine hmain.trans ?_
  have g₁ := hk₁ S v h hpr hr σ
  have g₂ := (hk₂ S v (j+2) (t-2) h hpr hr (by omega) σ).1
  have g₂' := hE₄ (v-(s-d)) (s-d) (by omega)
  have g₃ := hk₃ S v h hpr hr σ
  have hω : 0 ≤ F/(N*b) := by positivity
  have t₀ := factor_nonneg (ρ := p) (m := m) (j := j) hν hC hω (2^(j+t-s))
  have t₁ := factor_le (m := m) hr hν hp'.le hC hF.le hjt hs
  have t₂ := tariff (C' := C') (m := m) hr hν hC hC'.le hω hjt h4 hn (2^(j+t-s))
  set lc := legCoef ν p C C' (F/(N*b)) (ringFloor ν j) m n (2^(j+t-s)) j
  set rc := ringCoef ν p C (F/(N*b)) (ringFloor ν j) m n (2^(j+t-s)) j
  set pc := padCoef ν p C (F/(N*b)) m n (2^(j+t-s)) j
  set T := tupleFactor ν p C (F/(N*b)) m (2^(j+t-s)) j
  have hV := padUnit_pos hν p j hC
  have hfr : 0 ≤ freeCount m n := by unfold freeCount; positivity
  have hlc : 0 ≤ lc := by
    have := (NearLeg.width_pos hν p j).le
    have := (Threshold.boxDensity_pos hν (show 0 < 2^j by positivity)).le
    exact mul_nonneg t₀ (by positivity)
  have hrc : 0 ≤ rc := by
    have := (Threshold.axial_pos hν (2^j)).le
    exact mul_nonneg t₀ (by positivity)
  have hpc : 0 ≤ pc := mul_nonneg t₀ (by positivity)
  set x : ℝ := (n:ℝ)/N
  set Y : ℝ := ((2:ℝ)^s)^(3*(m+2))
  set X : ℝ := (2:ℝ)^t
  have hx : 0 ≤ x := by positivity
  have r₂ : B₀*(X^12*N)*(lc*K₁ + 54*rc*(K₂*(N*b)) + 4*pc*(K₃*(N*b))) ≤
      B₀*(Q * (Y * X^24 * (x^(m+1) + x^m))) := by
    have s₁ : lc*K₁ + 54*rc*(K₂*(N*b)) + 4*pc*(K₃*(N*b)) ≤
        (K₁+K₂+K₃) * (lc + 54*rc*(N*b) + 4*pc*(N*b)) := by
      have a₁ : 0 ≤ (K₂+K₃)*lc := by positivity
      have a₂ : 0 ≤ (K₁+K₃)*(54*rc*(N*b)) := by positivity
      have a₃ : 0 ≤ (K₁+K₂)*(4*pc*(N*b)) := by positivity
      linarith
    have s₂ : lc + 54*rc*(N*b) + 4*pc*(N*b) ≤
        T₁ * Y * X^6 / N^(m+2) * T₂ * X^6 * ((n:ℝ)^(m+1) + (n:ℝ)^m * N) :=
      t₂.trans (by gcongr)
    calc _ ≤ B₀*(X^12*N)*((K₁+K₂+K₃) * (T₁ * Y * X^6 / N^(m+2) * T₂ * X^6 * ((n:ℝ)^(m+1) + (n:ℝ)^m * N))) :=
          mul_le_mul_of_nonneg_left (s₁.trans (mul_le_mul_of_nonneg_left s₂ (by positivity))) (by positivity)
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
  set J₀ := inflow S v σ
  have q₁ : ENNReal.ofReal ε * load S.graph σ L τ S.q ≤ ENNReal.ofReal (B₀*ε) * I := by
    rw [mul_comm B₀,ENNReal.ofReal_mul hε.le,mul_assoc]
    exact mul_le_mul' le_rfl hE₂
  have q₂ : (∑ b, τ b * ENNReal.ofReal (lam b)) *
      (ENNReal.ofReal lc * load S.graph σ L (Adaptive.onPanel S v) S.q +
      54 * ENNReal.ofReal rc * final S.graph σ L (Adaptive.onPanel S v)
        (cellMax (base S.o v) (j+2) (5+(t-2))) S.q +
      4 * ENNReal.ofReal pc * final S.graph σ L (Adaptive.onPanel S v) (ballClock S.q (ball S v ρ)) S.q) ≤
      ENNReal.ofReal (B₀*(Q * (Y * X^24 * (x^(m+1) + x^m)))) * I := by
    have h₀ : ENNReal.ofReal lc * load S.graph σ L (Adaptive.onPanel S v) S.q +
        54 * ENNReal.ofReal rc * final S.graph σ L (Adaptive.onPanel S v)
          (cellMax (base S.o v) (j+2) (5+(t-2))) S.q +
        4 * ENNReal.ofReal pc * final S.graph σ L (Adaptive.onPanel S v) (ballClock S.q (ball S v ρ)) S.q ≤
        ENNReal.ofReal (lc*K₁ + 54*rc*(K₂*(N*b)) + 4*pc*(K₃*(N*b))) * J₀ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
        add_mul,add_mul]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · rw [ENNReal.ofReal_mul hlc,mul_assoc]
        exact mul_le_mul' le_rfl g₁
      · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 54*rc),ENNReal.ofReal_mul (by norm_num),
          show ENNReal.ofReal 54 = 54 by norm_num,mul_assoc (54 * ENNReal.ofReal rc)]
        exact mul_le_mul' le_rfl g₂
      · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4*pc),ENNReal.ofReal_mul (by norm_num),
          show ENNReal.ofReal 4 = 4 by norm_num,mul_assoc (4 * ENNReal.ofReal pc)]
        exact mul_le_mul' le_rfl g₃
    refine (mul_le_mul' le_rfl h₀).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul' le_rfl hE₁).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_comm (lc*K₁ + _ + _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal r₂) le_rfl
  have q₃ : ENNReal.ofReal ((F/(N*b))^(m+2)) * final S.graph σ L τ
      (crossing S.q (ball S v ρ) (base S.o v) (v-(s-d)) (5+(s-d)) m) S.q ≤
      ENNReal.ofReal (B₀*(E * ((2:ℝ)^s)^(-β))) * I := by
    rw [← r₃,ENNReal.ofReal_mul (by positivity),mul_assoc]
    exact mul_le_mul' le_rfl g₂'
  have q₄ : (ENNReal.ofReal c)⁻¹ * final S.graph σ L τ
      (fun s => lag ((medium hν v S hq).mark φ) S.q s * lag ((medium hν v S hq).mark φ) S.q s) S.q ≤
      ENNReal.ofReal (B₀*c⁻¹) * I := by
    rw [mul_comm B₀,ENNReal.ofReal_mul (by positivity),mul_assoc,ENNReal.ofReal_inv_of_pos hc]
    exact mul_le_mul' le_rfl hE₃
  have hz : 0 ≤ (ε^(m+1))⁻¹ := by positivity
  have hY : 0 ≤ Y * X^24 * (x^(m+1) + x^m) := by positivity
  have hs₀ : 0 ≤ ((2:ℝ)^s)^(-β) := by positivity
  refine (add_le_add (add_le_add q₁ (mul_le_mul' le_rfl (add_le_add q₂ q₃)))
    (add_le_add le_rfl q₄)).trans ?_
  rw [← add_mul,← mul_assoc,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hz,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    add_comm (ENNReal.ofReal c * _),← add_assoc,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
  unfold rate
  have w₁ : 0 ≤ B₀*(Q+E)*ε := by positivity
  have w₂ : 0 ≤ B₀*(1+E)*((ε^(m+1))⁻¹*(Y * X^24 * (x^(m+1) + x^m))) := by positivity
  have w₃ : 0 ≤ B₀*(1+Q)*((ε^(m+1))⁻¹*((2:ℝ)^s)^(-β)) := by positivity
  have w₄ : 0 ≤ B₀*(Q+E)*c⁻¹ := by positivity
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
