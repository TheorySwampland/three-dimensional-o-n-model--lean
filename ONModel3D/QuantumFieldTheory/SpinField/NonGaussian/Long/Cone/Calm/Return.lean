module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Light

/-! The estimate for chosen sets of light sites on the paths from a local window to the active
vertex. All readings of the whole path are those of the reversed path, which ends in the panel. Only
the separated tuples are priced at the active vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open Critical (slidingConstant slidingConstant_pos)
open Threshold (axial axial_pos)
open Height.Wave (Space)
open State (Window Arrival place)
open Bridge.Prediction (mem_observedSites)
open Relative.Probe (frame_row)
open Qualification (amplitude amplitude_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

theorem active_sum {S : Arrival} {v : ℕ} (F : ↥S.box → ℝ≥0∞) :
    ∑ x, ENNReal.ofReal (active v S x) * F x = ENNReal.ofReal (S.row v)⁻¹ * F S.a := by
  rw [Finset.sum_eq_single_of_mem S.a (Finset.mem_univ _) fun x _ hx => by
    rw [Order.active,ite_eq_right hx,ENNReal.ofReal_zero,zero_mul],Order.active,ite_eq_left rfl]

theorem active_inflow {S : Arrival} {v : ℕ} (hr : 0 < S.row v) :
    inflow S v (fun x => ENNReal.ofReal (active v S x)) = 1 := by
  rw [inflow,active_sum,← ENNReal.ofReal_mul (inv_pos.mpr hr).le]
  change ENNReal.ofReal ((S.row v)⁻¹ * S.row v) = 1
  rw [inv_mul_cancel₀ hr.ne',ENNReal.ofReal_one]

/-- The inflow of a local window. -/
theorem local_inflow (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) {S : Arrival} {v : ℕ}
    (h : Fit ν p A M S v) {F : ℝ} (hF : 0 ≤ F) {σ : ↥S.box → ℝ≥0∞}
    (hσ : ∀ y, σ y ≤ ENNReal.ofReal F * Adaptive.onPanel S v y) : inflow S v σ ≤ ENNReal.ofReal
      (F * (32^3*((2:ℝ)^v)^3) * (slidingConstant*32^2*(A*((2:ℝ)^v)^3*axial ν (2^v)))) := by
  have hs := slidingConstant_pos
  have hg := axial_pos hν (2^v)
  have hA := h.record.one
  have hbox : boxSum ν (2^v) ≤ A*((2:ℝ)^v)^3*axial ν (2^v) := by
    have h₁ := h.record.density v 0 rfl
    rw [Threshold.boxDensity,div_le_iff₀ (by positivity)] at h₁
    push_cast at h₁
    exact h₁.trans_eq (by ring)
  have hrow (a : ↥S.box) (ha : a ∈ S.panel v) : ∑ b ∈ S.panel v, response S.graph S.q a b ≤
      slidingConstant*32^2*(A*((2:ℝ)^v)^3*axial ν (2^v)) :=
    (frame_row hν h.ready.intact.upper ((mem_observedSites ..).mp ha)).trans
      (mul_le_mul_of_nonneg_left hbox (by positivity))
  set E := slidingConstant*32^2*(A*((2:ℝ)^v)^3*axial ν (2^v))
  calc inflow S v σ ≤ ∑ a, ENNReal.ofReal F * Adaptive.onPanel S v a * ENNReal.ofReal E := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : a ∈ S.panel v
        · exact mul_le_mul' (hσ a) (ENNReal.ofReal_le_ofReal (hrow a ha))
        · have := hσ a
          rw [Adaptive.onPanel,ite_eq_right ha,mul_zero] at this
          rw [nonpos_iff_eq_zero.mp this,zero_mul]
          exact zero_le
    _ = _ := by
        rw [← Finset.sum_mul,← Finset.mul_sum,panel_total h.ready hM,← ENNReal.ofReal_mul hF,
          ← ENNReal.ofReal_mul (by positivity)]

theorem settle_far (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) {l : List (Space → ℝ)} {φ : Space → ℝ} (hl : Windows l ρ)
    (hφ : Window φ ρ) {F w ε : ℝ} (hF : 0 ≤ F) (hw : 0 ≤ w) (hε : 0 < ε) : ∃ (C : ℝ) (v₀ : ℕ), 0 ≤ C ∧
      ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v), v₀ ≤ v → ∀ σ : ↥S.box → ℝ≥0∞,
        (∀ y, σ y ≤ ENNReal.ofReal F * Adaptive.onPanel S v y) →
        ∀ B : (↥S.box → ℝ) → Set ↥S.box, Seen B → (∀ r, ∀ x ∈ B r, x ∈ light ν S v ρ w) →
        part S.graph σ (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
          ((medium hν v S h.ready.intact.nonneg).mark φ) (fun x => ENNReal.ofReal (active v S x)) B S.q ≤
          ENNReal.ofReal ε + ENNReal.ofReal C * mass S.graph σ
            (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
              (fun u r => (medium hν v S h.ready.intact.nonneg).size (B r) *
                leg S.graph (fun x => ENNReal.ofReal (active v S x)) u r) S.q := by
  obtain ⟨β,hβ,hcell⟩ := tide_cell (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨γ,hγ,hγ',hshed⟩ := shed_final (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨T,m,α,κ,ht⟩ := exists_tuned hβ hγ hγ'
  obtain ⟨D,D',C,C',C₀,hD,hD',hC,hC',hC₀,hT⟩ := priced_far hν hp hp' (m+2) ht.odd (by omega)
  obtain ⟨K₀,s₀,hK₀,hlit⟩ := light_lit (p := p) hν hp hp' hM hρ A
  obtain ⟨K₁,hK₁,hk₁⟩ := tide_leg (p := p) (A := A) hν hp hp' hM hρ hA hl.reverse
  obtain ⟨K₂,hK₂,hk₂⟩ := hcell l.reverse hl.reverse m
  obtain ⟨K₃,hK₃,hk₃⟩ := hshed l.reverse hl.reverse
  obtain ⟨K₄,hK₄,hk₄⟩ := tide_lag (p := p) (A := A) hν hp hp' hM hρ hA hl.reverse hφ
  have hs := slidingConstant_pos
  let K₅ := C₀*(9217*A^2)*K₀*w*32^3*(slidingConstant*32^2*A)
  let K := K₁+K₂+K₃+K₄+K₅
  have hK₅ : 0 ≤ K₅ := by positivity
  obtain ⟨C₁,v₀,hC₁,hc⟩ := settle_end (p := p) (A := A) (M := M) hν hp hp' hM hρ hA hγ hγ' ht hD hC hD' hC' s₀
    hl hφ (B₀ := F*K) (by positivity) hε
  refine ⟨C₁,v₀,hC₁,fun S v h hv σ hσ B hB hlight => ?_⟩
  set τ : ↥S.box → ℝ≥0∞ := fun x => ENNReal.ofReal (active v S x)
  have hq := h.ready.intact.nonneg
  have hr : 0 < S.row v := h.ready.row_pos
  have hI : inflow S v τ = 1 := active_inflow hr
  suffices hter : Terminal ν hν p ρ β γ m D C D' C' s₀ l φ (F*K) S v hq h.ready.intact.origin σ τ
      (inflow S v τ) (light ν S v ρ w) by
    have := hc S v h hv σ τ _ _ hter B hB (fun r x hx => (hlight r x hx).1) hlight
    rwa [hI,mul_one] at this
  have hN : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hb := amplitude_pos hν (2^v)
  have hg := axial_pos hν (2^v)
  have hlm := measurable_lag ((medium hν v S hq).mark φ) S.q
  have hend {x : ℝ≥0∞} {a a' : ℝ} (ha : a ≤ a'*K) (hx : x ≤ ENNReal.ofReal F *
      (ENNReal.ofReal a * inflow S v τ)) : x ≤ ENNReal.ofReal (F*(a'*K)) * inflow S v τ := by
    rw [← mul_assoc,← ENNReal.ofReal_mul hF] at hx
    exact hx.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hF)) le_rfl)
  have hmap : (l.map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞)).reverse =
      l.reverse.map (medium hν v S hq).mark := List.map_reverse.symm
  -- the price of the active vertex
  let lam (s : ℕ) (_ : ↥S.box) : ℝ := distance ν C₀ (2^(v-s)) (K₀*(((2:ℝ)^s)^6*(w*(S.row v/((2:ℝ)^v)^3))))
  have hH (s : ℕ) : 0 ≤ K₀*(((2:ℝ)^s)^6*(w*(S.row v/((2:ℝ)^v)^3))) := by positivity
  have hlam (s : ℕ) : 0 ≤ lam s := fun _ => distance_nonneg hν hC₀.le (hH s) _
  have hsum (s t : ℕ) (hs₁ : s + 2 ≤ v) (hst : s ≤ t) : (∑ b, τ b * ENNReal.ofReal (lam s b)) * inflow S v σ ≤
      ENNReal.ofReal (F*K * (((2:ℝ)^t)^12 * ((2:ℝ)^v)^3)) * inflow S v τ := by
    rw [active_sum,hI,mul_one]
    refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (distance_le hν h.record hC₀.le (hH s) hs₁))) (local_inflow hν hM h hF hσ)).trans ?_
    have hr' := (inv_pos.mpr hr).le
    rw [← ENNReal.ofReal_mul hr',← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hX : (1:ℝ) ≤ 2^t := one_le_pow₀ one_le_two
    have hXY : ((2:ℝ)^s)^9 ≤ ((2:ℝ)^t)^12 := (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ one_le_two hst) 9).trans (pow_le_pow_right₀ hX (by norm_num))
    calc _ = F*K₅*(((2:ℝ)^s)^9*((2:ℝ)^v)^3) := by
          simp only [K₅]
          field_simp
      _ ≤ F*K*(((2:ℝ)^t)^12*((2:ℝ)^v)^3) := by
          have : K₅ ≤ K := by simp only [K]; linarith
          gcongr
  have hP (s : ℕ) (hs₀ : s₀ ≤ s) (hs₁ : s + 2 ≤ v) := hT h.ready.intact.origin hq h.ready.intact.upper
    h.pristine (hlit S v h s w hs₀ (by omega) hw)
  have hact (b : ↥S.box) (hb : τ b ≠ 0) : b = S.a := by
    by_contra hn
    exact hb (by simp only [τ,Order.active,ite_eq_right hn,ENNReal.ofReal_zero])
  refine ⟨fun j t s hjt h4 hs hs₀ => ⟨lam s,hlam s,fun b hb => ?_,hsum s t (by omega) (by omega)⟩,
    fun s hs hs₀ => ⟨lam s,hlam s,fun b hb => ?_,hsum s v hs (by omega)⟩,?_,?_,fun i u hiu => ?_,
      fun i u hiu hu hin => ?_⟩
  · rw [hact b hb,hjt]
    refine (hP s hs₀ (by omega)).1 j ?_
    rw [show 4 = 2^2 by norm_num,← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [hact b hb]
    refine (hP s hs₀ hs).2 ?_
    rw [show 4 = 2^2 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [load_reverse S.graph hq,hmap]
    have := hend (a := K₁) (a' := 1) (by simp only [K]; linarith) ((load_scale S.graph (σ := τ) hq hσ).trans
      (mul_le_mul' le_rfl (hk₁ S v h.ready h.pristine h.record τ)))
    rwa [one_mul] at this
  · rw [final_reverse S.graph (X := fun s => lag ((medium hν v S hq).mark φ) S.q s *
      lag ((medium hν v S hq).mark φ) S.q s) (hlm.mul hlm),hmap]
    have := hend (a := K₄) (a' := 1) (by simp only [K]; linarith) ((final_end S.graph (σ := τ) hq
      (hlm.mul hlm) hσ).trans (mul_le_mul' le_rfl (hk₄ S v h.ready h.pristine h.record τ)))
    rwa [one_mul] at this
  · rw [final_reverse S.graph (measurable_crossing _ _ _ _ _ _),hmap]
    have := hend (a' := (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β)) (by
      have h₁ : K₂ ≤ K := by simp only [K]; linarith
      have h₂ : 0 ≤ (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β) := by positivity
      calc _ = (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β) * K₂ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ h₂) ((final_end S.graph (σ := τ) hq
      (measurable_crossing _ _ _ _ _ _) hσ).trans (mul_le_mul' le_rfl
        (hk₂ S v i u h.ready h.pristine h.record hiu τ).2))
    refine this.trans_eq (congrArg (ENNReal.ofReal · * _) (by ring))
  · have hm := size_measurable (medium hν v S hq) (shed_seen S v i ρ)
    refine (mass_final S.graph hq fun r s _ hs _ => size_mono _ (shed_mono hs)).trans ?_
    rw [final_reverse S.graph hm,hmap]
    have := hend (a' := ((2:ℝ)^u)^(-γ)) (by
      have h₁ : K₃ ≤ K := by simp only [K]; linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)) ((final_end S.graph (σ := τ) hq hm hσ).trans
        (mul_le_mul' le_rfl (hk₃ S v i u h.ready h.pristine h.record hiu hu hin τ)))
    refine this.trans_eq (congrArg (ENNReal.ofReal · * _) (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
