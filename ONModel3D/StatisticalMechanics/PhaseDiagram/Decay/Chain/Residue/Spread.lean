module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Move

/-! Words with one or two labels at each of two points: a double or ordinary label at the
point and a window in a ring around it. They are separated with constants which only
depend on the scale, and one window may be replaced by a close one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε K D δ L : ℝ} {p q : Space} {R n : ℕ} {a a' b b' : Atom}

/-- A window in a ring around `p`. -/
def Ring (K : ℝ) (R : ℕ) (ε : ℝ) (p : Space) (a : Atom) : Prop :=
  a.weight ≤ K ∧ ∀ x ∈ a.region, ε / 2 ≤ ‖point R x - p‖ ∧ ‖point R x - p‖ ≤ 2 * ε

/-- A label at `p`. -/
def Dot (K : ℝ) (R : ℕ) (p : Space) (a : Atom) : Prop :=
  a.weight ≤ K ∧ ∀ x ∈ a.region, ‖point R x - p‖ ≤ 2 / R

theorem dist_lower (hR : 1 ≤ R) {x y : Site} {t : ℝ} (h : 2 * t ≤ ‖point R x - point R y‖) :
    t * R ≤ dist x y := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 := norm_point_sub hR x y
  nlinarith

theorem site_norm (hR : 1 ≤ R) {x : Site} {t : ℝ} (h : ‖point R x‖ ≤ t) : ‖x‖ ≤ t * R := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg ((norm_nonneg _).trans h) hR'.le)).mpr fun l => ?_
  have h1 := (Tensor.abs_apply_le (point R x) l).trans h
  rwa [Tensor.point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hR'] at h1

/-- Two points with a ring and a label each. -/
theorem spread_two (hε : 0 < ε) (hR : 1 ≤ R) (h16 : 16 / ε ≤ R) (hp : ‖p‖ ≤ D) (hq : ‖q‖ ≤ D)
    (hpq : 6 * ε ≤ ‖p - q‖) (ha : Ring K R ε p a) (ha' : Dot K R p a') (hb : Ring K R ε q b)
    (hb' : Dot K R q b') : Spread (ε / 8) (D + 2 * ε) K R [a,a',b,b'] := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 : 2 / (R:ℝ) ≤ ε / 8 := by
    rw [div_le_iff₀ hR']
    rw [div_le_iff₀ hε] at h16
    linarith
  have hsize {c : Space} (hc : ‖c‖ ≤ D) {x : Site} (hx : ‖point R x - c‖ ≤ 2 * ε) :
      ‖x‖ ≤ (D + 2 * ε) * R := site_norm hR (by linarith [norm_le_norm_sub_add (point R x) c])
  have hself {c : Space} {x y : Site} (hx : ε / 2 ≤ ‖point R x - c‖)
      (hy : ‖point R y - c‖ ≤ 2 / R) : ε / 8 * R ≤ dist x y := dist_lower hR (by
    have := norm_sub_norm_le (point R x - c) (point R y - c)
    rw [sub_sub_sub_cancel_right] at this
    linarith)
  have hcross {x y : Site} (hx : ‖point R x - p‖ ≤ 2 * ε) (hy : ‖point R y - q‖ ≤ 2 * ε) :
      ε / 8 * R ≤ dist x y := dist_lower hR (by
    have h2 : ‖p - q‖ ≤ ‖point R x - p‖ + ‖point R x - point R y‖ + ‖point R y - q‖ := by
      calc ‖p - q‖ = ‖-(point R x - p) + (point R x - point R y) + (point R y - q)‖ := by
            congr 1
            abel
        _ ≤ _ := (norm_add₃_le).trans (by rw [norm_neg])
    linarith)
  have h2ε : 2 / (R:ℝ) ≤ 2 * ε := by linarith
  constructor
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨ha.1,fun x hx => hsize hp (ha.2 x hx).2⟩
    · exact ⟨ha'.1,fun x hx => hsize hp ((ha'.2 x hx).trans h2ε)⟩
    · exact ⟨hb.1,fun x hx => hsize hq (hb.2 x hx).2⟩
    · exact ⟨hb'.1,fun x hx => hsize hq ((hb'.2 x hx).trans h2ε)⟩
  · simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq,List.Pairwise.nil,and_true,IsEmpty.forall_iff,implies_true]
    exact ⟨⟨fun x hx y hy => hself (ha.2 x hx).1 (ha'.2 y hy),
      fun x hx y hy => hcross (ha.2 x hx).2 (hb.2 y hy).2,
      fun x hx y hy => hcross (ha.2 x hx).2 ((hb'.2 y hy).trans h2ε)⟩,
      ⟨fun x hx y hy => hcross ((ha'.2 x hx).trans h2ε) (hb.2 y hy).2,
      fun x hx y hy => hcross ((ha'.2 x hx).trans h2ε) ((hb'.2 y hy).trans h2ε)⟩,
      fun x hx y hy => hself (hb.2 x hx).1 (hb'.2 y hy)⟩

theorem weight_nonneg (a : Atom) : 0 ≤ a.weight := by
  cases a with
  | pole s x => exact zero_le_one
  | wave s w => exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Spread.sublist {A B : List Atom} (h : Spread δ L K R B) (hs : A.Sublist B) :
    Spread δ L K R A := ⟨fun a ha => h.bounded a (hs.subset ha),h.apart.sublist hs⟩

/-- Replace one window by another one in a separated word. -/
theorem swap_spread (hb : Bounded i j ν) (n : ℕ) (hδ : 0 < δ) (L : ℝ) (hK : 1 ≤ K) :
    ∃ (M : ℝ) (R₀ : ℕ), 0 < M ∧ ∀ R ≥ R₀, ∀ (U V : List Atom) (s : Bool) (w w' : Site →₀ ℝ),
      U.length + V.length + 1 ≤ n → Spread δ L K R (U ++ .wave s w :: V) →
        Spread δ L K R (U ++ .wave s w' :: V) →
          |mean i j ν R (U ++ .wave s w :: V) - mean i j ν R (U ++ .wave s w' :: V)| ≤
            M * (Atom.wave s (w - w')).weight := by
  classical
  obtain ⟨M,R₀,h1⟩ := hb n δ L K hδ
  refine ⟨max M 1,R₀,by positivity,fun R hR U V s w w' hn hw hw' => ?_⟩
  rw [mean_wave_sub]
  let κ := (Atom.wave s (w - w')).weight
  have hκ0 : 0 ≤ κ := weight_nonneg _
  rcases hκ0.eq_or_lt with h0 | h0
  · have h2 : w - w' = 0 := by
      by_contra hne
      obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr hne
      have h3 : |(w - w') x| ≤ κ := Finset.single_le_sum (f := fun x => |(w - w') x|)
        (fun _ _ => abs_nonneg _) hx
      rw [← h0] at h3
      exact Finsupp.mem_support_iff.mp hx (abs_nonpos_iff.mp h3)
    have h3 := mean_wave_smul (i := i) (j := j) (ν := ν) (R := R) U V s 0 (0 : Site →₀ ℝ)
    rw [zero_smul,zero_mul] at h3
    rw [h2,h3,abs_zero]
    exact mul_nonneg (by positivity) (weight_nonneg _)
  · have h2 : w - w' = κ • (κ⁻¹ • (w - w')) := by rw [smul_smul,mul_inv_cancel₀ h0.ne',one_smul]
    have hreg : ∀ x ∈ (Atom.wave s (κ⁻¹ • (w - w'))).region,
        x ∈ (Atom.wave s w).region ∨ x ∈ (Atom.wave s w').region := fun x hx =>
      Finset.mem_union.mp (Finsupp.support_sub (Finsupp.support_smul hx))
    have h3 : Spread δ L K R (U ++ .wave s (κ⁻¹ • (w - w')) :: V) := by
      constructor
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact hw.bounded d (List.mem_append_left _ hd)
        rcases List.mem_cons.mp hd with rfl | hd
        · constructor
          · have h4 : (Atom.wave s (κ⁻¹ • (w - w'))).weight = κ⁻¹ * κ := by
              simp only [κ,Atom.weight]
              rw [Finsupp.sum_smul_index (by simp)]
              simp only [abs_mul,Finsupp.sum,← Finset.mul_sum]
              rw [abs_of_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
            rw [h4,inv_mul_cancel₀ h0.ne']
            exact hK
          · intro x hx
            rcases hreg x hx with h5 | h5
            · exact (hw.bounded _ (List.mem_append_right _ List.mem_cons_self)).2 x h5
            · exact (hw'.bounded _ (List.mem_append_right _ List.mem_cons_self)).2 x h5
        · exact hw.bounded d (List.mem_append_right _ (List.mem_cons_of_mem _ hd))
      · have h4 := List.pairwise_append.mp hw.apart
        have h4' := List.pairwise_append.mp hw'.apart
        have h5 := List.pairwise_cons.mp h4.2.1
        have h5' := List.pairwise_cons.mp h4'.2.1
        refine List.pairwise_append.mpr ⟨h4.1,List.pairwise_cons.mpr ⟨fun d hd x hx y hy => ?_,
          h5.2⟩,fun d hd e he => ?_⟩
        · rcases hreg x hx with h6 | h6
          · exact h5.1 d hd x h6 y hy
          · exact h5'.1 d hd x h6 y hy
        · rcases List.mem_cons.mp he with rfl | he
          · intro x hx y hy
            rcases hreg y hy with h6 | h6
            · exact h4.2.2 d hd _ List.mem_cons_self x hx y h6
            · exact h4'.2.2 d hd _ List.mem_cons_self x hx y h6
          · exact h4.2.2 d hd e (List.mem_cons_of_mem _ he)
    have h4 := (h1 R hR _ (by simpa [add_assoc] using hn) h3).trans (le_max_left M 1)
    rw [h2,mean_wave_smul,abs_mul,abs_of_pos h0,← h2,mul_comm]
    exact mul_le_mul_of_nonneg_right h4 h0.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
