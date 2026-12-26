module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Trial

/-! The unnormalized low martingales and the change of center at one record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report

open Table.Partition (LinearOn size size_nonneg size_sq)

variable {N : ℕ+} {S : Finset Site} {K r : ℕ}

theorem Major.size_le {n W : Type} [Fintype n] [DecidableEq n] {X : W → n → ℝ}
    {a : ℝ} (h : Major X a) (t : W) : size (X t) ≤ a := by
  obtain ⟨ha,C,_,hn,hc⟩ := h
  refine le_of_pow_le_pow_left₀ (by exact two_ne_zero : 2 ≠ 0) ha ?_
  rw [← norm_outer (p := 7/2) (by norm_num)]
  exact (Schatten.norm_mono (by norm_num) (outer_pos _) (hc t)).trans hn

theorem Major.single {n W : Type} [Fintype n] [DecidableEq n] {X : W → n → ℝ}
    {a : ℝ} (h : Major X a) (t : W) (x : n) : |X t x| ≤ a := by
  refine le_trans ?_ (h.size_le t)
  refine le_of_pow_le_pow_left₀ (by exact two_ne_zero : 2 ≠ 0) (size_nonneg _) ?_
  rw [sq_abs,size_sq]
  exact single_le_sum (fun i _ => sq_nonneg _) (mem_univ x)

namespace Trial

variable (T : Trial N S K r) {k : ℕ} {ξ : Record K}

theorem lin (h : T.Good k ξ) : LinearOn (T.E k ξ) T.Q ∧ T.E k ξ (fun _ => 1) = 1 := by
  have eq (F) (hF : Ladder.Walk.Tame T.μ F) :
      T.E k ξ F = T.P.kept T.q T.μ T.G k (fun _ => F) ξ := center_eq T.reg
    (T.keep.indicator K) (T.keep.measurable K) k ξ hF
  refine ⟨?_,?_⟩
  · have hb (x : ↥S) (ω) : |T.Q x ω| ≤ 1/Real.sqrt (unit T.i T.j T.ν T.R) := by
      rw [Q,scaled,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right (T.sig.bounded _ _) (Real.sqrt_nonneg _)
    have h₁ := Table.Partition.linearOn_kept (P := T.P) (G := T.G) T.reg
      (fun x => (T.tame x).1) hb (indicator_integrable (T.keep.indicator K) (T.keep.measurable K)) k ξ
    intro I y s c
    have h₂ (B : Finset I) := Ladder.Walk.Tame.prod B fun i => T.tame (y i)
    rw [eq _ (Ladder.Walk.tame_sum s fun B _ => (h₂ B).mul (Ladder.Walk.Tame.const (c B)))]
    refine (h₁ I y s c).trans (sum_congr rfl fun B _ => ?_)
    rw [eq _ (h₂ B)]
  rw [eq _ (Ladder.Walk.Tame.const 1)]
  have hπ : 0 < T.pi k ξ := lt_of_lt_of_le (by norm_num) h.1
  exact Table.Partition.kept_one hπ.ne'

theorem low_eq (h : T.Good k ξ) (e : Fin r) (I : Set ↥S) (B : Finset (Fin r)) (x : ↥B → ↥S) :
    T.M e I B k ξ x = T.pi k ξ * relative (state T.μ) (T.E k ξ) T.Q (T.position e I) B x := by
  have ht : Ladder.Walk.Tame T.μ (Tensor.appell (state T.μ) T.Q x) := by
    unfold Tensor.appell Tensor.corrected
    exact Ladder.Walk.tame_sum _ fun B _ =>
      (Ladder.Walk.Tame.prod B fun i => T.tame (x i)).mul (Ladder.Walk.Tame.const _)
  have eq : T.E k ξ (Tensor.appell (state T.μ) T.Q x) =
      T.P.kept T.q T.μ T.G k (fun _ => Tensor.appell (state T.μ) T.Q x) ξ :=
    center_eq T.reg (T.keep.indicator K) (T.keep.measurable K) k ξ ht
  have hπ : 0 < T.P.cond T.q T.μ k T.G ξ := lt_of_lt_of_le (by norm_num) h.1
  rw [M,low,relative,eq,Protocol.kept,pi,mul_left_comm,mul_div_cancel₀ _ hπ.ne']

theorem low_empty (e : Fin r) (I : Set ↥S) (k : ℕ) (ξ : Record K)
    (x : ↥(∅ : Finset (Fin r)) → ↥S) : T.M e I ∅ k ξ x = T.pi k ξ := by
  have he : IsEmpty ↥(∅ : Finset (Fin r)) := ⟨fun i => notMem_empty _ i.2⟩
  have hm : mask (T.position e I) ∅ x = 1 := by
    unfold mask
    exact ite_eq_left fun i => isEmptyElim i
  simp only [M,low,Table.Partition.appell_eq,Table.Partition.removed_empty,hm,mul_one,one_mul,pi]

theorem knowM (e : Fin r) (I : Set ↥S) (B : Finset (Fin r)) (k : ℕ) :
    T.tree.Known k (T.M e I B k) := fun ξ η h => by
  funext x
  rw [M,low,low,T.P.known_cond ξ η h]

/-- The ordinary marked bounds at a time. -/
def Ordinary (a : ℝ) (k : ℕ) (ξ : Record K) : Prop :=
  ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/T.R ≤ u → u ≤ 1 → ∀ B : Finset (Fin r), #B ≤ 3 →
    size (T.M e (band S t u T.R) B k ξ) ≤ a * factor e (u ^ (1/50 : ℝ)) B

theorem knowOrdinary (a : ℝ) (k : ℕ) : T.tree.Known k (T.Ordinary a k) := by
  have h₁ (ξ η) (h : Same k ξ η) (hb : T.Ordinary a k ξ) : T.Ordinary a k η := by
    intro e t u hu hv B hc
    rw [← T.knowM e (band S t u T.R) B k ξ η h]
    exact hb e t u hu hv B hc
  exact fun ξ η h => propext ⟨h₁ ξ η h,h₁ η ξ (Same.symm h)⟩

/-- The small variation condition for a whole segment. -/
def Varies (ξ : Record K) (e : Fin r) (I : Set ↥S) (θ d : ℝ) (a : ℕ)
    {W : Type} (k : W → ℕ) : Prop :=
  ∀ B : Finset (Fin r), #B ≤ 3 →
    Major (fun t x => T.M e I B (k t) ξ x - T.M e I B a ξ x) (d * factor e θ B)

theorem shift {a : ℕ} {e : Fin r} {I : Set ↥S} {θ d c : ℝ} {W : Type} {k : W → ℕ}
    (ha : T.Good a ξ) (hk : ∀ t, T.Good (k t) ξ) (hc : 1 ≤ c) (hθ : 0 ≤ θ) (hd : 0 ≤ d)
    (hs : 100000*d*c^4 ≤ (r:ℝ)⁻¹ ^ 3)
    (ht : ∀ B : Finset (Fin r), #B ≤ 3 → size (T.M e I B a ξ) ≤ c * factor e θ B)
    (hv : T.Varies ξ e I θ d a k) :
    Shift T.Q (T.position e I) e θ (fun t => T.E (k t) ξ) (fun _ => T.E a ξ) := by
  have he (t) : |T.pi (k t) ξ - T.pi a ξ| ≤ d := by
    have he : IsEmpty ↥(∅ : Finset (Fin r)) := ⟨fun i => notMem_empty _ i.2⟩
    have h₁ := (hv ∅ (by simp)).single t (fun i => isEmptyElim i)
    simpa only [low_empty,factor,notMem_empty,ite_false,mul_one] using h₁
  refine shift_of_low (state T.μ) _ hc hd hθ hs (fun t => T.lin (hk t)) (fun _ => T.lin ha)
    (fun t => (hk t).1) (fun _ => ha.1) he ?_
  intro B _ hB
  have h₁ := (Major.const (W := W) (T.M e I B a ξ)).mono (ht B hB)
  have h₂ := hv B hB
  have e₁ (s : ℕ) (hs : T.Good s ξ) : T.M e I B s ξ = fun x =>
      T.pi s ξ * relative (state T.μ) (T.E s ξ) T.Q (T.position e I) B x :=
    funext (T.low_eq hs e I B)
  rw [e₁ _ ha] at h₁
  simp only [e₁ _ ha,e₁ _ (hk _)] at h₂
  exact ⟨h₁,h₂⟩

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
