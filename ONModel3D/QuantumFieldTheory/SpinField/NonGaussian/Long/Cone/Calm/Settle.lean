module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Stack

/-! The estimate for a chosen set at one arrival state. The first layer pays with the volume of the
set, and the remaining layers sum to a negative power of the ratio of the first scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open Height.Wave (Space)
open State (Window Arrival place)
open Qualification (amplitude amplitude_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q : I → ℝ} {σ τ φ : I → ℝ≥0∞} {L : List (I → ℝ≥0∞)}

/-- The marks on a set covered by two sets. -/
theorem part_cover (hq : 0 ≤ q) {B P Q : (I → ℝ) → Set I} (hP : Seen P) (h : ∀ r, B r ⊆ P r ∪ Q r) :
    part g σ L φ τ B q ≤ part g σ L φ τ P q + part g σ L φ τ Q q := by
  unfold _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.part
  rw [← mass_add g (measurable_part g hP φ τ)]
  refine mass_mono g hq fun u r _ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : y ∈ B r
  · rw [Set.indicator_of_mem hy]
    rcases h r hy with h' | h'
    · rw [Set.indicator_of_mem h']; exact le_self_add
    · rw [Set.indicator_of_mem h' (f := fun y => φ y * beat g τ u y r)]; exact le_add_self
  · rw [Set.indicator_of_notMem hy]; exact zero_le
end

/-- The sites of B which are not sound at the scales of the layers from a up to t. -/
def rest (S : Arrival) (v a : ℕ) (B : (↥S.box → ℝ) → Set ↥S.box) (t : ℕ) (r : ↥S.box → ℝ) : Set ↥S.box :=
  {y | y ∈ B r ∧ ∀ i, a ≤ i → i < t → y ∉ sound S (v-i) r}

theorem rest_seen {S : Arrival} {v a : ℕ} {B : (↥S.box → ℝ) → Set ↥S.box} (hB : Seen B) (t : ℕ) :
    Seen (rest S v a B t) := fun y => by
  have : {r | y ∈ rest S v a B t r} = {r | y ∈ B r} ∩ ⋂ i ∈ Finset.Ico a t, {r | y ∈ sound S (v-i) r}ᶜ := by
    ext r
    simp only [rest,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Finset.mem_Ico,Set.mem_compl_iff,and_imp]
  rw [this]
  exact (hB y).inter (Finset.measurableSet_biInter _ fun i _ => (sound_seen S (v-i) y).compl)

/-- The estimate for chosen sets, for any terminal weight with the inputs of the layers. -/
theorem settle_end (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) {β γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) {T m : ℕ} {α κ : ℝ}
    (ht : Tuned β γ T m α κ) {D D' : ℕ} {C C' : ℝ} (hD : 0 < D) (hC : 0 < C) (hD' : 0 < D') (hC' : 0 < C')
    (s₀ : ℕ) {l : List (Space → ℝ)} {φ : Space → ℝ} (hl : Windows l ρ)
    (hφ : Window φ ρ) {B₀ ε : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 < ε) : ∃ (C₁ : ℝ) (v₀ : ℕ), 0 ≤ C₁ ∧
      ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v), v₀ ≤ v → ∀ (σ τ : ↥S.box → ℝ≥0∞)
        (I : ℝ≥0∞) (Pool : Set ↥S.box), Terminal ν hν p ρ β γ m D C D' C' s₀ l φ B₀ S v
          h.ready.intact.nonneg h.ready.intact.origin σ τ I Pool →
        ∀ B : (↥S.box → ℝ) → Set ↥S.box, Seen B → (∀ r, ∀ x ∈ B r, x ∈ ball S v ρ) →
        (∀ r, ∀ x ∈ B r, x ∈ Pool) →
        part S.graph σ (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
          ((medium hν v S h.ready.intact.nonneg).mark φ) τ B S.q ≤
          ENNReal.ofReal ε * I + ENNReal.ofReal C₁ * mass S.graph σ
            (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
              (fun u r => (medium hν v S h.ready.intact.nonneg).size (B r) * leg S.graph τ u r) S.q := by
  obtain ⟨d',hd'⟩ := rung_end (p := p) (A := A) (ρ := ρ) (M := M) hν hp hp' hM hρ hA β m hD hC
  obtain ⟨K₁,hK₁,hk₁⟩ := hd' l φ hl hφ B₀ hB₀
  obtain ⟨t₀,ht₀⟩ := level (p := p) (A := A) (M := M) hν hp hp' hM hρ hA hγ hγ' ht hD hC hD' hC' s₀
  obtain ⟨K₂,hK₂,hk₂⟩ := ht₀ l φ hl hφ B₀ hB₀
  have hκ := ht.kappa
  let w : ℝ := (2:ℝ)^(-κ)
  have hw₀ : 0 < w := by positivity
  have hw₁ : w < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hw (t : ℕ) : ((2:ℝ)^t)^(-κ) = w^t := by
    simp only [w]
    rw [← Real.rpow_natCast 2 t,← Real.rpow_mul zero_le_two,← Real.rpow_mul_natCast zero_le_two]
    congr 1
    ring
  let H : ℝ := K₁*(3+2^β) + (K₂/(1-w) + K₂)
  have h1w : 0 < 1-w := by linarith
  have hH : 0 ≤ H := by positivity
  obtain ⟨a₀,ha₀⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(H+1) by positivity) hw₁
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (2/(16-ρ)) (one_lt_two (α := ℝ))
  have hρ' : 0 < 16-ρ := by linarith
  have hT := ht.two
  let a := a₀ + t₀ + 5 + T*(d'+s₀) + e
  have hda : d'+s₀ ≤ a/T := (Nat.le_div_iff_mul_le (by omega)).mpr (by simp only [a]; rw [mul_comm]; omega)
  have hsa : a/T + 2 ≤ a := by
    have : a/T ≤ a/2 := Nat.div_le_div_left hT (by norm_num)
    omega
  have hwa : w^a*(H+1) ≤ ε := by
    have h₁ : w^a ≤ w^a₀ := pow_le_pow_of_le_one hw₀.le hw₁.le (by omega)
    exact ((mul_le_mul_of_nonneg_right (h₁.trans ha₀.le) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity)))
  let z : ℝ := ((((2:ℝ)^a)^(-α))^(m+1))⁻¹ * (((2:ℝ)^(a/T))^(3*(m+2)) * ((2:ℝ)^a)^24) * (3*2^m)
  have hz : 0 < z := by positivity
  let η : ℝ := min 1 (w^a/z)
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨v₁,hv₁⟩ := pow_unbounded_of_one_lt η⁻¹ (one_lt_two (α := ℝ))
  let c : ℝ := ((2:ℝ)^a)^κ
  have hc : 0 < c := by positivity
  refine ⟨c*η⁻¹,a+v₁,by positivity,fun S v h hv σ τ J Pool hT₀ B hB hball hPool => ?_⟩
  have hq := h.ready.intact.nonneg
  let N := medium hν v S hq
  set L : List (↥S.box → ℝ≥0∞) := l.map N.mark
  obtain ⟨lam,hlam,hpr,hE⟩ := hT₀.pads (v-a) a (a/T) (by omega) (by omega) hsa (by omega)
  have hav : a ≤ v := by omega
  have hηN : 1 ≤ η*((2:ℝ)^v)^3 := by
    rw [← inv_le_iff_one_le_mul₀' hη]
    calc η⁻¹ ≤ 2^v₁ := hv₁.le
      _ ≤ 2^v := pow_le_pow_right₀ one_le_two (by omega)
      _ ≤ ((2:ℝ)^v)^3 := le_self_pow₀ (one_le_pow₀ one_le_two) (by norm_num)
  obtain ⟨hn,hx,hn'⟩ := quota_spec hηN
  set n := quota v η
  let P : (↥S.box → ℝ) → Set ↥S.box := fun r => B r ∩ sound S (v-a) r
  have hP : Seen P := fun y => (hB y).inter (sound_seen S (v-a) y)
  have hgeo : 2*(2:ℝ)^(v-a) < (16-ρ)*2^v := by
    have h₁ : 2 < (16-ρ)*2^a := by
      have h₂ : (2:ℝ)^e ≤ 2^a := pow_le_pow_right₀ one_le_two (by omega)
      have := (div_lt_iff₀ hρ').mp (he.trans_le h₂)
      linarith
    have h₃ : (2:ℝ)^v = 2^(v-a) * 2^a := by rw [← pow_add]; congr 1; omega
    rw [h₃]
    nlinarith [mul_lt_mul_of_pos_right h₁ (by positivity : (0:ℝ) < 2^(v-a))]
  have g₁ := hk₁ S v (v-a) a (a/T) n h.ready h.pristine h.record (by omega) (by omega) hsa (by omega) hgeo hn
    P hP (fun r _ _ x hx => ⟨hball r x hx.1,hx.2⟩) (((2:ℝ)^a)^(-α)) c (by positivity) hc σ τ Pool lam J hlam
      hpr (fun r x hx => hPool r x hx.1) hE hT₀.load hT₀.lag hT₀.cross
  have hrate : rate m a (a/T) β (((2:ℝ)^a)^(-α)) c ((n:ℝ)/((2:ℝ)^v)^3) ≤ (3+2^β)*w^a := by
    set x := (n:ℝ)/((2:ℝ)^v)^3
    have hx₀ : 0 ≤ x := by positivity
    have hη₁ : η ≤ 1 := min_le_left _ _
    have hm : 1 ≤ m := by obtain ⟨k,hk⟩ := ht.odd; omega
    have h₁ : x^(m+1) + x^m ≤ 3*2^m*η := by
      have h₂ : x^m ≤ 2^m*η := by
        refine (pow_le_pow_left₀ hx₀ hx m).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hη.le hη₁ (by omega)) (by positivity)
      have h₃ : x ≤ 2 := by linarith
      rw [pow_succ]
      nlinarith [pow_nonneg hx₀ m]
    have h₂ : ((2:ℝ)^a)^(-α) ≤ w^a := by
      rw [← hw]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (neg_le_neg ht.first)
    have h₃ : c⁻¹ = w^a := by simp only [c]; rw [← Real.rpow_neg (by positivity),hw]
    have h₄ := ht.close a
    rw [hw] at h₄
    have h₅ : ((((2:ℝ)^a)^(-α))^(m+1))⁻¹ * (((2:ℝ)^(a/T))^(3*(m+2)) * ((2:ℝ)^a)^24 * (x^(m+1) + x^m)) ≤ w^a := by
      calc _ ≤ ((((2:ℝ)^a)^(-α))^(m+1))⁻¹ * (((2:ℝ)^(a/T))^(3*(m+2)) * ((2:ℝ)^a)^24 * (3*2^m*η)) := by gcongr
        _ = z*η := by simp only [z]; ring
        _ ≤ z*(w^a/z) := mul_le_mul_of_nonneg_left (min_le_right _ _) hz.le
        _ = w^a := mul_div_cancel₀ _ hz.ne'
    unfold rate
    rw [h₃,mul_add]
    linarith
  have hsm : ∀ u, Measurable fun r => N.size (B r) * leg S.graph τ u r := fun u =>
    (size_measurable N hB).mul (measurable_leg S.graph τ u)
  have g₂ : ENNReal.ofReal c * mass S.graph σ L (fun u r => crowd P n r * leg S.graph τ u r) S.q ≤
      ENNReal.ofReal (c*η⁻¹) * mass S.graph σ L (fun u r => N.size (B r) * leg S.graph τ u r) S.q := by
    rw [ENNReal.ofReal_mul hc.le,mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [← mass_scale S.graph hsm]
    refine mass_mono S.graph hq fun u r _ _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul' ((crowd_size N P hn r).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hn')
      (size_mono N Set.inter_subset_left))) le_rfl
  let R := rest S v a B
  have hR (t : ℕ) : Seen (R t) := rest_seen hB t
  have hstep (k : ℕ) : a+1+k ≤ v+1 → part S.graph σ L (N.mark φ) τ (R (a+1)) S.q ≤
      ENNReal.ofReal (∑ t ∈ Finset.Ico (a+1) (a+1+k), K₂*w^t) * J +
        part S.graph σ L (N.mark φ) τ (R (a+1+k)) S.q := by
    induction k with
    | zero => intro _; exact le_add_self
    | succ k ih =>
      intro hk
      set t := a+1+k
      have hS : Seen fun r => R t r ∩ sound S (v-t) r := fun y => (hR t y).inter (sound_seen S (v-t) y)
      have h₁ := (hk₂ S v h σ τ J Pool hT₀ (fun r => R t r ∩ sound S (v-t) r) hS
        (fun r x hx => hball r x hx.1.1) (fun r x hx => hPool r x hx.1.1) (by omega)).2 t (by omega) (by omega) fun r x hx => ⟨hx.2,hball r x hx.1.1,by
          have := hx.1.2 (t-1) (by omega) (by omega)
          rwa [show v-(t-1) = v-t+1 by omega] at this⟩
      rw [hw] at h₁
      have h₂ := part_cover S.graph (σ := σ) (τ := τ) (φ := N.mark φ) (L := L) hq
        (B := R t) (Q := R (t+1)) hS fun r y hy => by
          by_cases hs : y ∈ sound S (v-t) r
          · exact .inl ⟨hy,hs⟩
          · refine .inr ⟨hy.1,fun i hi hit => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hit with h' | rfl
            · exact hy.2 i hi h'
            · exact hs
      refine (ih (by omega)).trans ((add_le_add le_rfl (h₂.trans (add_le_add h₁ le_rfl))).trans (le_of_eq ?_))
      rw [← add_assoc,← add_mul,show a+1+(k+1) = t+1 by omega,Finset.sum_Ico_succ_top (by omega),
        ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => by positivity) (by positivity)]
  have g₃ : part S.graph σ L (N.mark φ) τ (R (a+1)) S.q ≤
      ENNReal.ofReal ((K₂/(1-w) + K₂)*w^a) * J := by
    have h₁ := hstep (v-a) (by omega)
    rw [show a+1+(v-a) = v+1 by omega] at h₁
    have h₂ := (hk₂ S v h σ τ J Pool hT₀ (R (v+1)) (hR _) (fun r x hx => hball r x hx.1)
      (fun r x hx => hPool r x hx.1) (by omega)).1 fun r x hx =>
      ⟨hball r x hx.1,by simpa using hx.2 v hav (by omega)⟩
    rw [hw] at h₂
    refine (h₁.trans (add_le_add le_rfl h₂)).trans ?_
    rw [← add_mul,← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => by positivity) (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [← Finset.mul_sum]
    have h₃ := geom_sum_Ico_le_of_lt_one (m := a+1) (n := v+1) hw₀.le hw₁
    have h₄ : w^(a+1) ≤ w^a := pow_le_pow_of_le_one hw₀.le hw₁.le (by omega)
    have h₅ : w^v ≤ w^a := pow_le_pow_of_le_one hw₀.le hw₁.le hav
    have h₆ := h₃.trans (div_le_div_of_nonneg_right h₄ h1w.le)
    calc _ ≤ K₂*(w^a/(1-w)) + K₂*w^a := by gcongr
      _ = _ := by ring
  refine (part_cover S.graph hq (Q := R (a+1)) hP fun r y hy => ?_).trans ?_
  · by_cases hs : y ∈ sound S (v-a) r
    · exact .inl ⟨hy,hs⟩
    · refine .inr ⟨hy,fun i hi hit => ?_⟩
      rwa [show i = a by omega]
  refine (add_le_add (g₁.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hrate hK₁)) le_rfl) g₂)) g₃).trans ?_
  rw [add_right_comm,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
  refine le_trans ?_ hwa
  have : 0 ≤ w^a := by positivity
  simp only [H]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
