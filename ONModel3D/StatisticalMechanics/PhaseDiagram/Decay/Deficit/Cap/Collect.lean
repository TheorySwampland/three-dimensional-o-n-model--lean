module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Cover

/-! Combining the interiors and the reports at which a piece ends. At the last
report the current moment needs only the parent, while a loss is requested only if
the center in the actual child is eligible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Report


namespace Trial

variable {N : ℕ+} {S : Finset Site} {K r : ℕ} (T : Trial N S K r)
    {ξ : Record K} {a δ m : ℝ} {e : Fin r} {z : Index T.R}

/-- All low and kept-mass tests through the current time passed. -/
def Active (ξ : Record K) (k : ℕ) : Prop :=
  T.start ≤ k ∧ k ≤ T.stop ∧ ∀ l, T.start ≤ l → l ≤ k → T.Good l ξ

open scoped Classical in
/-- The times when the current or the lost Gram matrix is requested. -/
def times (pay : Bool) (ξ : Record K) : Finset ℕ :=
  {k ∈ range K | T.Active ξ k ∧ (pay = true → T.Good (k+1) ξ)}

theorem mem_times {pay : Bool} {k : ℕ} :
    k ∈ T.times pay ξ ↔ T.Active ξ k ∧ (pay = true → T.Good (k+1) ξ) := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨mem_range.mpr (h.1.2.1.trans_lt T.last),h⟩⟩

/-- The deterministic input from the ordinary thresholds and the static estimate. -/
def Admissible (a : ℝ) (ξ : Record K) : Prop := ∀ k, T.Active ξ k → T.Live a k ξ

/-- A common scale for the interiors and the extra reports. -/
def pieceSize (r : ℕ) (m : ℝ) := 2^r * fixedSize r m

theorem pieceSize_ge (hr : 1 ≤ r) (hm : 1 ≤ m) :
    3 * baseSize r ≤ pieceSize r m := by
  have h₂ : (2:ℝ) ≤ 2^r := le_self_pow₀ one_le_two (by omega)
  have h₁ : (3:ℝ) ≤ 2^r * 2^r * m := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hm)
    nlinarith
  exact (mul_le_mul_of_nonneg_right h₁ (baseSize_nonneg r)).trans_eq (by
    unfold pieceSize fixedSize
    ring)

theorem pieceSize_nonneg (hr : 1 ≤ r) (hm : 1 ≤ m) :
    0 ≤ pieceSize r m := (mul_nonneg (by norm_num) (baseSize_nonneg r)).trans (pieceSize_ge hr hm)

theorem edge_cost (hr : 1 ≤ r) (hm : 1 ≤ m) (z : Index T.R) :
    3 * baseSize r * Index.width z ^ (1/50:ℝ) ≤ pieceSize r m * Index.width z ^ (1/500:ℝ) :=
  mul_le_mul (pieceSize_ge hr hm) (Real.rpow_le_rpow_of_exponent_ge (Index.pos z)
    (Index.le z) (by norm_num)) (Real.rpow_nonneg (Index.pos z).le _) (pieceSize_nonneg hr hm)

variable {T} {n : ℕ}

open scoped Classical in
def chunk (s : T.Slice a δ) (ξ : Record K) (pay edge : Bool) : Finset ℕ :=
  if edge then
    if T.Live a (s.hi ξ) ξ ∧ (pay = true → T.Good (s.hi ξ + 1) ξ) then {s.hi ξ} else ∅
  else if s.ready ξ then s.inside ξ else ∅

theorem current_chunk (s : T.Slice a δ) (hr : 1 ≤ r) (hm : 1 ≤ m) (h : s.Interior m ξ)
    (edge : Bool) (e : Fin r) (z : Index T.R) :
    T.Current ξ (chunk s ξ false edge) (fun k => T.Z (T.E k ξ) e (T.region z) univ)
      (pieceSize r m * Index.width z ^ (1/500:ℝ)) := by
  classical
  cases edge with
  | false =>
    by_cases hl : s.ready ξ
    · simpa only [chunk,Bool.false_eq_true,ite_false,ite_eq_left hl,pieceSize] using (h hl e z).1
    simp only [chunk,Bool.false_eq_true,ite_false,ite_eq_right hl]
    exact T.current_empty _ _ _
  | true =>
    by_cases hl : T.Live a (s.hi ξ) ξ
    swap
    · simp only [chunk,ite_true,hl,false_and,ite_false]
      exact T.current_empty _ _ _
    simp only [chunk,ite_true,hl,Bool.false_eq_true,false_implies,and_self]
    have h₀ := hl _ ((s.start ξ).trans (s.ordered ξ)) le_rfl
    have h₁ := h₀.2.1 _ le_rfl (s.hi ξ).le_succ ξ (Same.refl _ _) h₀.1
      e (Index.left z) (Index.width z) (Index.ge z) (Index.le z) univ
    rw [factor,ite_eq_left (mem_univ e)] at h₁
    have hx : baseSize r ≤ 3 * baseSize r :=
      le_mul_of_one_le_left (baseSize_nonneg _) (by norm_num)
    have h₂ := h₁.trans ((mul_le_mul_of_nonneg_right hx
      (Real.rpow_nonneg (Index.pos z).le _)).trans (T.edge_cost hr hm z))
    obtain ⟨C,hC,hc,hk⟩ := T.single_bound (T.tame_Z _ _ _ _) h₂
    refine ⟨C,hC,hc,fun k hk' => ?_⟩
    rw [mem_singleton.mp hk']
    exact hk _ (mem_singleton_self _)

theorem cost_chunk (s : T.Slice a δ) (hr : 1 ≤ r) (hm : 1 ≤ m) (h : s.Interior m ξ)
    (edge : Bool) (e : Fin r) (z : Index T.R) :
    T.Cost ξ (chunk s ξ true edge) (fun k => T.Z (T.E (k+1) ξ) e (T.region z) univ)
      (pieceSize r m * Index.width z ^ (1/500:ℝ)) := by
  classical
  cases edge with
  | false =>
    by_cases hl : s.ready ξ
    · simpa only [chunk,Bool.false_eq_true,ite_false,ite_eq_left hl,pieceSize] using (h hl e z).2
    simp only [chunk,Bool.false_eq_true,ite_false,ite_eq_right hl]
    exact T.cost_empty _ _ _
  | true =>
    simp only [chunk,ite_true,true_implies]
    split_ifs with hl
    · have h₀ := hl.1 _ ((s.start ξ).trans (s.ordered ξ)) le_rfl
      have h₁ := T.moving_single h₀.1 h₀.2.1 hl.2 e (Index.left z) (Index.ge z) (Index.le z)
      exact T.cost_mono h₁.2 (mul_nonneg (mul_nonneg (by norm_num) (baseSize_nonneg _))
        (Real.rpow_nonneg (Index.pos z).le _)) (T.edge_cost hr hm z)
    exact T.cost_empty _ _ _

theorem chunk_cover (f : Fin n → T.Slice a δ) (pay : Bool) (ha : T.Admissible a ξ)
    (h : ∀ k, T.start ≤ k → k ≤ T.stop → ∃ i, (f i).lo ξ ≤ k ∧ k ≤ (f i).hi ξ) :
    ∀ k ∈ T.times pay ξ, ∃ i : Fin n × Bool, k ∈ chunk (f i.1) ξ pay i.2 := by
  classical
  intro k hk
  obtain ⟨hk,hk'⟩ := (T.mem_times).mp hk
  obtain ⟨i,hi,hi'⟩ := h k hk.1 hk.2.1
  have hl := ha k hk
  rcases hi'.lt_or_eq with h₁ | rfl
  · have h₂ : (f i).ready ξ := T.live_anti _ _ _ hi ξ hl
    exact ⟨(i,false),by simp [chunk,h₂,Slice.inside,hi,h₁]⟩
  exact ⟨(i,true),by simp [chunk,hl,ite_eq_left hk']⟩

/-- Both estimates on the whole test, still in the coordinates of its subtable. -/
def Combined (T : Trial N S K r) (b : ℝ) (ξ : Record K) : Prop :=
  ∀ (e : Fin r) (z : Index T.R),
    let v := b * Index.width z ^ (1/500:ℝ)
    T.Current ξ (T.times false ξ) (fun k => T.Z (T.E k ξ) e (T.region z) univ) v ∧
      T.Cost ξ (T.times true ξ) (fun k => T.Z (T.E (k+1) ξ) e (T.region z) univ) v

theorem combine (f : Fin n → T.Slice a δ) (hr : 1 ≤ r) (hm : 1 ≤ m) (ha : T.Admissible a ξ)
    (h : ∀ k, T.start ≤ k → k ≤ T.stop → ∃ i, (f i).lo ξ ≤ k ∧ k ≤ (f i).hi ξ)
    (hi : ∀ i, (f i).Interior m ξ) :
    T.Combined (n*2*pieceSize r m) ξ := by
  intro e z
  have h₁ := T.current_cover (chunk_cover f false ha h)
    (fun i => current_chunk _ hr hm (hi i.1) i.2 e z)
  have h₂ := T.cost_cover (fun _ _ => T.tame_Z _ _ _ _ _)
    (chunk_cover f true ha h) (fun i => cost_chunk _ hr hm (hi i.1) i.2 e z)
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,
    Nat.cast_ofNat,← mul_assoc] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
