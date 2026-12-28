module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Tide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Settle
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Return

/-! The reverse reading from a local window to the active vertex.
Only the separated tuples require the price of the distant end.
The remaining terms come from whole paths ending in the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Bridge.Chain.Marks (lag measurable_lag)
open Adaptive (distance distance_nonneg)
open Critical (slidingConstant slidingConstant_pos)
open Threshold (axial axial_pos)
open Height.Wave (Space)
open Long.Cone.State (Window)
open Long.Cone.Calm (distance_le exists_tuned size_measurable size_mono)
open Qualification (amplitude amplitude_pos)
open Long.Cone.Order hiding medium media active
open Arrival
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

/-- The inflow of a local window. -/
theorem local_inflow (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) {S : Arrival} {v : ℕ}
    (h : Fit ν p A M S v) {F : ℝ} (hF : 0 ≤ F) {σ : S.I → ℝ≥0∞}
    (hσ : ∀ y, σ y ≤ ENNReal.ofReal F * onPanel S v y) : inflow S v σ ≤ ENNReal.ofReal
      (F * (32^3*((2:ℝ)^v)^3) * ((2*(slidingConstant*32^2))*(A*((2:ℝ)^v)^3*axial ν (2^v)))) := by
  have hs := slidingConstant_pos
  have hg := axial_pos hν (2^v)
  have hA := h.record.one
  have hbox : boxSum ν (2^v) ≤ A*((2:ℝ)^v)^3*axial ν (2^v) := by
    have h₁ := h.record.density v 0 rfl
    rw [Threshold.boxDensity,div_le_iff₀ (by positivity)] at h₁
    push_cast at h₁
    exact h₁.trans_eq (by ring)
  have hrow (a : S.I) (ha : a ∈ S.panel v) : ∑ b ∈ S.panel v, response S.graph S.q a b ≤
      (2*(slidingConstant*32^2))*(A*((2:ℝ)^v)^3*axial ν (2^v)) :=
    (le_of_eq (Finset.sum_congr rfl fun b _ => response_comm S.graph S.q a b)).trans <|
      (frame_row hν hM h.ready h.bounds a ha).trans
      (mul_le_mul_of_nonneg_left hbox (by positivity))
  set E := (2*(slidingConstant*32^2))*(A*((2:ℝ)^v)^3*axial ν (2^v))
  calc inflow S v σ ≤ ∑ a, ENNReal.ofReal F * onPanel S v a * ENNReal.ofReal E := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : a ∈ S.panel v
        · exact mul_le_mul' (hσ a) (ENNReal.ofReal_le_ofReal (hrow a ha))
        · have := hσ a
          rw [onPanel,ite_eq_right ha,mul_zero] at this
          rw [nonpos_iff_eq_zero.mp this,zero_mul]
          exact zero_le
    _ = _ := by
        rw [← Finset.sum_mul,← Finset.mul_sum,panel_total h.ready hM,← ENNReal.ofReal_mul hF,
          ← ENNReal.ofReal_mul (by positivity)]

theorem settle_far (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) {l : List (Space → ℝ)} {φ : Space → ℝ} (hl : Windows l ρ)
    (hφ : Window φ ρ) {F w ε : ℝ} (hF : 0 ≤ F) (hw : 0 ≤ w) (hε : 0 < ε) : ∃ (C : ℝ) (v₀ : ℕ), 0 ≤ C ∧
      ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v), v₀ ≤ v → ∀ σ : S.I → ℝ≥0∞,
        (∀ y, σ y ≤ ENNReal.ofReal F * onPanel S v y) →
        ∀ B : (S.I → ℝ) → Set S.I, Seen B → (∀ r, ∀ x ∈ B r, x ∈ light ν S v ρ w) →
        part S.graph σ (l.map (medium hν v S h.ready.nonneg).mark : List (S.I → ℝ≥0∞))
          ((medium hν v S h.ready.nonneg).mark φ) (fun x => ENNReal.ofReal (active v S x)) B S.q ≤
          ENNReal.ofReal ε + ENNReal.ofReal C * Long.Cone.Order.mass S.graph σ
            (l.map (medium hν v S h.ready.nonneg).mark : List (S.I → ℝ≥0∞))
              (fun u r => (medium hν v S h.ready.nonneg).size (B r) *
                leg S.graph (fun x => ENNReal.ofReal (active v S x)) u r) S.q := by
  obtain ⟨β,hβ,hcell⟩ := tide_cell (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨γ,hγ,hγ',hshed⟩ := shed_final (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨T,m,α,κ,ht⟩ := exists_tuned hβ hγ hγ'
  obtain ⟨D,D',C,C',C₀,hD,hD',hC,hC',hC₀,hT⟩ := priced_far (A := A) (M := M) hν hp hp' (m+2) ht.odd (by omega)
  obtain ⟨K₀,s₀,hK₀,hlit⟩ := light_lit (p := p) hν hp hp' hM hρ A
  obtain ⟨K₁,hK₁,hk₁⟩ := tide_leg (p := p) (A := A) hν hp hp' hM hρ hA hl.reverse
  obtain ⟨K₂,hK₂,hk₂⟩ := hcell l.reverse hl.reverse m
  obtain ⟨K₃,hK₃,hk₃⟩ := hshed l.reverse hl.reverse
  obtain ⟨K₄,hK₄,hk₄⟩ := tide_lag (p := p) (A := A) hν hp hp' hM hρ hA hl.reverse hφ
  have hs := slidingConstant_pos
  let K₅ := C₀*(9217*A^2)*K₀*w*32^3*((2*(slidingConstant*32^2))*A)
  let K := K₁+K₂+K₃+K₄+K₅
  have hK₅ : 0 ≤ K₅ := by positivity
  obtain ⟨C₁,v₀,hC₁,hc⟩ := settle_end (p := p) (A := A) (M := M) hν hp hp' hM hρ hA hγ hγ' ht hD hC hD' hC' s₀
    hl hφ (B₀ := F*K) (by positivity) hε
  refine ⟨C₁,max v₀ (2*(l.reverse.length+(m+1))),hC₁,
    fun S v h hv₀ σ hσ B hB hlight => ?_⟩
  obtain ⟨hv,hlen⟩ := max_le_iff.mp hv₀
  have hmv : m+2 ≤ v := by omega
  set τ : S.I → ℝ≥0∞ := fun x => ENNReal.ofReal (active v S x)
  have hq := h.ready.nonneg
  have hr : 0 < S.row v := h.ready.row_pos
  have hI : inflow S v τ = 1 := active_inflow hr
  suffices hter : Terminal ν hν p ρ β γ m D C D' C' s₀ l φ (F*K) S v hq σ τ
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
  have hmap : (l.map (medium hν v S hq).mark : List (S.I → ℝ≥0∞)).reverse =
      l.reverse.map (medium hν v S hq).mark := List.map_reverse.symm
  -- the price of the active vertex
  let lam (s : ℕ) (_ : S.I) : ℝ := distance ν C₀ (2^(v-s)) (K₀*(((2:ℝ)^s)^6*(w*(S.row v/((2:ℝ)^v)^3))))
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
  have hP (s : ℕ) (hs₀ : s₀ ≤ s) (hs₁ : s + 2 ≤ v) :=
    hT h hmv (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le v s))
      (hlit S v h s w hs₀ (by omega) hw)
  have hact (b : S.I) (hb : τ b ≠ 0) : b = S.a := by
    by_contra hn
    exact hb (by simp only [τ,Arrival.active,ite_eq_right hn,ENNReal.ofReal_zero])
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
      (mul_le_mul' le_rfl (hk₁ S v h (by omega) τ)))
    rwa [one_mul] at this
  · rw [final_reverse S.graph (X := fun s => lag ((medium hν v S hq).mark φ) S.q s *
      lag ((medium hν v S hq).mark φ) S.q s) (hlm.mul hlm),hmap]
    have := hend (a := K₄) (a' := 1) (by simp only [K]; linarith) ((Long.Cone.Calm.final_end S.graph (σ := τ) hq
      (hlm.mul hlm) hσ).trans (mul_le_mul' le_rfl (hk₄ S v h (by omega) τ)))
    rwa [one_mul] at this
  · rw [final_reverse S.graph (measurable_crossing S _ _ _ _ _ _),hmap]
    have := hend (a' := (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β)) (by
      have h₁ : K₂ ≤ K := by simp only [K]; linarith
      have h₂ : 0 ≤ (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β) := by positivity
      calc _ = (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β) * K₂ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ h₂) ((Long.Cone.Calm.final_end S.graph (σ := τ) hq
      (measurable_crossing S _ _ _ _ _ _) hσ).trans (mul_le_mul' le_rfl
        (hk₂ S v i u h hlen hiu τ).2))
    refine this.trans_eq (congrArg (ENNReal.ofReal · * _) (by ring))
  · have hm := size_measurable (medium hν v S hq) (shed_seen S v i ρ)
    refine (mass_final S.graph hq fun r s _ hs _ => size_mono _ (shed_mono hs)).trans ?_
    rw [final_reverse S.graph hm,hmap]
    have := hend (a' := ((2:ℝ)^u)^(-γ)) (by
      have h₁ : K₃ ≤ K := by simp only [K]; linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)) ((Long.Cone.Calm.final_end S.graph (σ := τ) hq hm hσ).trans
        (mul_le_mul' le_rfl (hk₃ S v i u h (by omega) hiu hu hin τ)))
    refine this.trans_eq (congrArg (ENNReal.ofReal · * _) (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
