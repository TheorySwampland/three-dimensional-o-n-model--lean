module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Reflect

/-! Lattice words close to a clear word of pieces. They are uniformly bounded, and a
change of one window by a function of small total weight changes the mean little. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {K : ℝ} {R : ℕ}

/-- A lattice label at distance `O(1/R)` from a piece. -/
def Near (K : ℝ) (R : ℕ) (a : Atom) (c : Piece) : Prop :=
  a.weight ≤ K ∧ ∀ x ∈ a.region, ∃ p ∈ c.region, ‖point R x - p‖ ≤ 4 / R

theorem near_atom {W : List Piece} (h : ∀ c ∈ W, c.Regular) :
    ∃ K : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ c ∈ W, Near K R (c.atom R) c := by
  obtain ⟨L,C,h1⟩ := exists_size h
  refine ⟨C,fun R hR c hc => ⟨(h1 R hR c hc).1,fun x hx => ?_⟩⟩
  obtain ⟨p,hp,h2⟩ := region_near hR hx
  exact ⟨p,hp,h2.trans (by gcongr; norm_num)⟩

theorem spread_near {W : List Piece} (h : Clear W) (K : ℝ) : ∃ δ L : ℝ, 0 < δ ∧
    ∀ᶠ R : ℕ in atTop, ∀ A : List Atom, List.Forall₂ (Near K R) A W → Spread δ L K R A := by
  obtain ⟨δ,hδ,h1⟩ := exists_gap h.1 h.2
  have h2 : ∃ D : ℝ, ∀ c ∈ W, ∀ p ∈ c.region, ‖p‖ ≤ D := by
    have h3 (V : List Piece) (hV : ∀ c ∈ V, c.Regular) :
        ∃ D : ℝ, ∀ c ∈ V, ∀ p ∈ c.region, ‖p‖ ≤ D := by
      induction V with
      | nil => exact ⟨0,by simp⟩
      | cons c V ih =>
        obtain ⟨D,hD⟩ := ih fun b hb => hV b (List.mem_cons_of_mem _ hb)
        obtain ⟨D',hD'⟩ := (region_compact (hV c List.mem_cons_self)).isBounded.exists_norm_le
        refine ⟨max D D',fun b hb p hp => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (hD' p hp).trans (le_max_right _ _)
        · exact (hD b hb p hp).trans (le_max_left _ _)
    exact h3 W h.1
  obtain ⟨D,hD⟩ := h2
  refine ⟨δ / 4,D + 4,by positivity,?_⟩
  have hev : ∀ᶠ R : ℕ in atTop, 16 / δ ≤ (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev,eventually_ge_atTop 1] with R hR2 hR1 A hA
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have h4 : 4 / (R:ℝ) ≤ δ / 4 := by
    rw [div_le_iff₀ hR']
    rw [div_le_iff₀ hδ] at hR2
    linarith
  constructor
  · intro a ha
    obtain ⟨c,hc,h5⟩ : ∃ c ∈ W, Near K R a c := by
      obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp ha
      have hn' : n < W.length := hA.length_eq ▸ hn
      exact ⟨W[n],List.getElem_mem hn',hA.get hn hn'⟩
    refine ⟨h5.1,fun x hx => ?_⟩
    obtain ⟨p,hp,h6⟩ := h5.2 x hx
    have h7 : ‖point R x‖ ≤ D + 4 := by
      have h8 := norm_le_norm_sub_add (point R x) p
      have h9 : 4 / (R:ℝ) ≤ 4 := div_le_self (by norm_num) (by exact_mod_cast hR1)
      linarith [hD c hc p hp]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg ((norm_nonneg _).trans h7)
      hR'.le)).mpr fun l => ?_
    have h8 := (Tensor.abs_apply_le (point R x) l).trans h7
    rwa [Tensor.point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hR'] at h8
  · rw [List.pairwise_iff_getElem] at h1 ⊢
    intro m n hm hn hmn x hx y hy
    have hm' : m < W.length := hA.length_eq ▸ hm
    have hn' : n < W.length := hA.length_eq ▸ hn
    obtain ⟨p,hp,h5⟩ := (hA.get hm hm').2 x hx
    obtain ⟨q,hq,h6⟩ := (hA.get hn hn').2 y hy
    have h7 := h1 m n hm' hn' hmn p hp q hq
    have h8 := norm_point_sub hR1 x y
    have h9 : dist p q ≤ ‖point R x - p‖ + ‖point R x - point R y‖ + ‖point R y - q‖ := by
      rw [dist_eq_norm]
      calc ‖p - q‖ = ‖-(point R x - p) + (point R x - point R y) + (point R y - q)‖ := by
            congr 1
            abel
        _ ≤ _ := (norm_add₃_le).trans (by rw [norm_neg])
    nlinarith

/-- Uniform bound of all words close to a clear word. -/
theorem Bounded.near (hb : Bounded i j ν) {W : List Piece} (h : Clear W) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℕ in atTop, ∀ A : List Atom, List.Forall₂ (Near K R) A W →
      |mean i j ν R A| ≤ M := by
  obtain ⟨δ,L,hδ,h1⟩ := spread_near h K
  obtain ⟨M,R₀,h2⟩ := hb W.length δ L K hδ
  refine ⟨max M 1,by positivity,?_⟩
  filter_upwards [h1,eventually_ge_atTop R₀] with R h3 h4 A hA
  exact (h2 R h4 A hA.length_eq.le (h3 A hA)).trans (le_max_left _ _)

theorem mean_wave_sub (U V : List Atom) (s : Bool) (w w' : Site →₀ ℝ) :
    mean i j ν R (U ++ .wave s w :: V) - mean i j ν R (U ++ .wave s w' :: V) =
      mean i j ν R (U ++ .wave s (w - w') :: V) := by
  have h (σ : SpinConfiguration N) : value i j ν R (U ++ .wave s (w - w') :: V) σ =
      value i j ν R (U ++ .wave s w :: V) σ - value i j ν R (U ++ .wave s w' :: V) σ := by
    have h1 : (Atom.wave s (w - w')).value i j ν R σ =
        (Atom.wave s w).value i j ν R σ - (Atom.wave s w').value i j ν R σ := by
      simp only [Atom.value]
      rw [Finsupp.sum_sub_index (by intros; push_cast; ring)]
      cases s <;> simp [signed,sub_div]
    simp only [value_append]
    simp only [value,List.map_cons,List.prod_cons,h1]
    ring
  simp only [mean,h]
  rw [integral_sub (integrable_value _ _ _ _ _) (integrable_value _ _ _ _ _),Complex.sub_re]

theorem mean_wave_smul (U V : List Atom) (s : Bool) (c : ℝ) (w : Site →₀ ℝ) :
    mean i j ν R (U ++ .wave s (c • w) :: V) = c * mean i j ν R (U ++ .wave s w :: V) := by
  have h (σ : SpinConfiguration N) : value i j ν R (U ++ .wave s (c • w) :: V) σ =
      c * value i j ν R (U ++ .wave s w :: V) σ := by
    have h1 : (Atom.wave s (c • w)).value i j ν R σ =
        c * (Atom.wave s w).value i j ν R σ := by
      simp only [Atom.value]
      rw [Finsupp.sum_smul_index (by simp)]
      simp only [Complex.ofReal_mul,mul_assoc,Finsupp.sum,← Finset.mul_sum]
      cases s <;> simp [signed,mul_div_assoc]
    simp only [value_append]
    simp only [value,List.map_cons,List.prod_cons,h1]
    ring
  simp only [mean,h]
  rw [integral_const_mul,Complex.re_ofReal_mul]

/-- Two windows close to the same piece whose difference has small weight. -/
theorem swap_small (hb : Bounded i j ν) {W W' : List Piece} {c : Piece} (h : Clear (W ++ c :: W'))
    (K : ℝ) (hK : 1 ≤ K) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℕ in atTop, ∀ (U V : List Atom) (s : Bool)
      (w w' : Site →₀ ℝ), List.Forall₂ (Near K R) U W → List.Forall₂ (Near K R) V W' →
        Near K R (.wave s w) c → Near K R (.wave s w') c →
          |mean i j ν R (U ++ .wave s w :: V) - mean i j ν R (U ++ .wave s w' :: V)| ≤
            M * (Atom.wave s (w - w')).weight := by
  classical
  obtain ⟨M,hM,h1⟩ := hb.near h K
  refine ⟨M,hM,h1.mono fun R hR U V s w w' hU hV hw hw' => ?_⟩
  rw [mean_wave_sub]
  let κ := (Atom.wave s (w - w')).weight
  have hκ0 : 0 ≤ κ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases hκ0.eq_or_lt with h0 | h0
  · have h2 : w - w' = 0 := by
      by_contra hne
      obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr hne
      have h3 : |(w - w') x| ≤ κ := Finset.single_le_sum (f := fun x => |(w - w') x|)
        (fun _ _ => abs_nonneg _) hx
      rw [← h0] at h3
      exact Finsupp.mem_support_iff.mp hx (abs_nonpos_iff.mp h3)
    have h3 : mean i j ν R (U ++ .wave s (w - w') :: V) = 0 := by
      have := mean_wave_smul (i := i) (j := j) (ν := ν) (R := R) U V s 0 (0 : Site →₀ ℝ)
      rw [zero_smul,zero_mul] at this
      rw [h2]
      exact this
    rw [h3,abs_zero]
    positivity
  · have h2 : w - w' = κ • (κ⁻¹ • (w - w')) := by rw [smul_smul,mul_inv_cancel₀ h0.ne',one_smul]
    have h3 : Near K R (.wave s (κ⁻¹ • (w - w'))) c := by
      constructor
      · have h4 : (Atom.wave s (κ⁻¹ • (w - w'))).weight = κ⁻¹ * κ := by
          simp only [κ,Atom.weight]
          rw [Finsupp.sum_smul_index (by simp)]
          simp only [abs_mul,Finsupp.sum,← Finset.mul_sum]
          rw [abs_of_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
        rw [h4,inv_mul_cancel₀ h0.ne']
        exact hK
      · intro x hx
        have h4 := Finsupp.support_sub (Finsupp.support_smul hx)
        rcases Finset.mem_union.mp h4 with h5 | h5
        · exact hw.2 x h5
        · exact hw'.2 x h5
    have h4 := hR _ (List.rel_append hU (List.Forall₂.cons h3 hV))
    rw [h2,mean_wave_smul,abs_mul,abs_of_pos h0,← h2,mul_comm]
    exact mul_le_mul_of_nonneg_right h4 h0.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
