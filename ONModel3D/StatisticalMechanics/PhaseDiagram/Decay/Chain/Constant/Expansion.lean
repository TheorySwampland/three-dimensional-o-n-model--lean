module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Room
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Small
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Split

/-! An ordinary label is the sum of its contractions with the points of the word, item 5 of
the survey. The label is averaged over a collar, the contents of the word are shrunk to the
scale `e`, the remainder at each point is `O(e ^ (1/4))` when the other contents are
expanded again, and the distant remainder is `O(M ^ (-1/2))`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem expansion (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (hm : Mean i j ν) : Expansion i j ν := by
  intro n c κ s u r ε ε' L hε h1 h2 hcc huc ⟨a,ha⟩ hu hc
  have hr0 : 0 < r := by linarith
  have hd (k l : Fin n) (hkl : k ≠ l) : 4 * r < ‖c k - c l‖ := (hcc k l hkl).dist
  have hdu (k : Fin n) : 4 * r < ‖u - c k‖ := (huc k).dist
  set δ := r / 2
  have hδ : 0 < δ := by positivity
  have hball {k l : Fin n} (hkl : k ≠ l) {a b : ℝ} (hab : a + b ≤ 4 * r) :
      Disjoint (closedBall (c k) a) (closedBall (c l) b) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rw [mem_closedBall,dist_eq_norm] at hx hy
    have g1 := norm_sub_le_norm_sub_add_norm_sub (c k) x (c l)
    rw [norm_sub_rev (c k) x] at g1
    linarith [hd k l hkl]
  have hfin : (List.finRange n).Pairwise fun k k' =>
      Disjoint (closedBall (c k) (3 / 2 * ε)) (closedBall (c k') (3 / 2 * ε)) :=
    (List.nodup_finRange n).pairwise_of_forall_ne fun k _ l _ hkl => hball hkl (by linarith)
  have room {V : List Piece} {l : List (Fin n)} (hV : Clear V) (hl : l.Sublist (List.finRange n))
      (hV' : ∀ b ∈ V, ∀ k ∈ l, Disjoint b.region (closedBall (c k) (3 / 2 * ε))) :
      Room L (3 / 2 * ε) c l V :=
    ⟨hV,fun k _ => by linarith [hc k],hfin.sublist hl,hV'⟩
  have hεε (l : List (Fin n)) : ∀ k ∈ l, 0 < (fun _ : Fin n => ε) k ∧
      3 / 2 * (fun _ : Fin n => ε) k ≤ 3 / 2 * ε := fun k _ => ⟨hε,le_rfl⟩
  let rest (k : Fin n) : List Piece := content L (fun _ => ε) c κ ((List.finRange n).erase k)
  have hrest (k : Fin n) : Clear (rest k) :=
    (room (V := []) ⟨by simp,List.Pairwise.nil⟩ List.erase_sublist (by simp)).clear_append (hεε _)
  -- the remainders at the points
  have hnear (k : Fin n) := near_small (p := c k) (u := u) (r := r) (d := r) (δ := δ) h hij hf hr
    (hrest k) hδ (by simp only [δ]; linarith) hr0 (fun x hx => by
      have g1 := norm_sub_le_norm_sub_add_norm_sub u x (c k)
      rw [norm_sub_rev u x] at g1
      linarith [hdu k]) (fun b hb q hq x hx => by
      obtain ⟨l,hl,hb⟩ := List.mem_flatMap.mp hb
      have hlk : l ≠ k := ((List.nodup_finRange n).mem_erase_iff.mp hl).1
      have g1 := Kind.inside hε L (κ l) b hb hq
      rw [mem_closedBall,dist_eq_norm] at g1
      have g2 := norm_sub_le_norm_sub_add_norm_sub (c l) q (c k)
      have g3 := norm_sub_le_norm_sub_add_norm_sub q x (c k)
      rw [norm_sub_rev (c l) q] at g2
      rw [norm_sub_rev q x] at g3
      linarith [hd l k hlk]) (κ k)
  choose C hC hnear using hnear
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  -- the scale of the contents
  obtain ⟨e,he,he1,heε,heη⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ε ∧
      (∑ k, C k) * e ^ (1/4 : ℝ) < η / 3 := by
    have g1 : Tendsto (fun e : ℝ => (∑ k, C k) * e ^ (1/4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have g2 : Tendsto (fun e : ℝ => e ^ (1/4 : ℝ)) (𝓝[>] 0) (𝓝 ((0:ℝ) ^ (1/4 : ℝ))) :=
        (Real.continuousAt_rpow_const 0 (1/4) (.inr (by norm_num))).tendsto.mono_left
          nhdsWithin_le_nhds
      have g3 := g2.const_mul (∑ k, C k)
      rwa [Real.zero_rpow (by norm_num),mul_zero] at g3
    have g3 : ∀ᶠ e : ℝ in 𝓝[>] 0, e < min 1 ε :=
      (eventually_lt_nhds (lt_min one_pos hε)).filter_mono nhdsWithin_le_nhds
    obtain ⟨e,⟨g4,g5⟩,g6⟩ := ((g1.eventually_lt_const (by positivity : 0 < η / 3)).and g3).and
      self_mem_nhdsWithin |>.exists
    exact ⟨e,g6,(g5.trans_le (min_le_left _ _)).le,(g5.trans_le (min_le_right _ _)).le,g4⟩
  have hee (l : List (Fin n)) : ∀ k ∈ l, 0 < (fun _ : Fin n => e) k ∧
      3 / 2 * (fun _ : Fin n => e) k ≤ 3 / 2 * ε := fun k _ => ⟨he,by dsimp only; linarith⟩
  let W := content L (fun _ => ε) c κ (List.finRange n)
  let W₁ := content L (fun _ => e) c κ (List.finRange n)
  have hW₁ : Clear W₁ :=
    (room (V := []) ⟨by simp,List.Pairwise.nil⟩ (List.Sublist.refl _) (by simp)).clear_append (hee _)
  have hin : ∀ b ∈ W₁, ∃ k, b.region ⊆ closedBall (c k) (3 / 2 * e) := fun b hb => by
    obtain ⟨k,-,hb⟩ := List.mem_flatMap.mp hb
    exact ⟨k,Kind.inside he L (κ k) b hb⟩
  -- the distant radius
  obtain ⟨D,hD,hfar⟩ := far_small (u := u) (D := L) h hij hf hr hW₁ hδ fun b hb q hq => by
    obtain ⟨k,hk⟩ := hin b hb
    have g1 := hk hq
    rw [mem_closedBall,dist_eq_norm] at g1
    linarith [norm_le_norm_sub_add q (c k),hc k]
  obtain ⟨M,hM2,hML,hMu,hMη⟩ : ∃ M : ℝ, 2 ≤ M ∧ 2 * (L:ℝ) ≤ M ∧ 2 * (‖u‖ + 2 * δ) ≤ M ∧
      D * (M / 2) ^ (-(1/2) : ℝ) < η / 3 := by
    have g1 : Tendsto (fun M : ℝ => D * (M / 2) ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
      have g2 := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul D
      rwa [mul_zero] at g2
    obtain ⟨M,⟨g3,g4⟩,g5,g6⟩ := (((g1.eventually_lt_const (by positivity : 0 < η / 3)).and
      (eventually_ge_atTop 2)).and ((eventually_ge_atTop (2 * (L:ℝ))).and
        (eventually_ge_atTop (2 * (‖u‖ + 2 * δ))))).exists
    exact ⟨M,g4,g5,g6,g3⟩
  have hM0 : 0 < M := by linarith
  obtain ⟨L',hL'⟩ := exists_nat_gt (2 * M)
  have hLL' : (L:ℝ) < L' := by linarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  -- the windows change
  have hspot : Clear [Piece.spot s u] := ⟨by simp [Piece.Regular],List.pairwise_singleton _ _⟩
  have T1 : Tendsto (fun R => read i j ν (.spot s u :: W) R - read i j ν (.spot s u :: W₁) R)
      atTop (𝓝 0) := (room hspot (List.Sublist.refl _) (by
        intro b hb k _
        rw [List.mem_singleton.mp hb]
        refine disjoint_left.mpr fun x hx hy => ?_
        rw [show x = u from hx,mem_closedBall,dist_eq_norm] at hy
        linarith [hdu k])).change hn (hεε _) (hee _)
  have T2 := hm W₁ s L u δ hδ (by simp only [δ]; linarith) hW₁ ⟨a,fun b hb p hp => by
    obtain ⟨k,hk⟩ := hin b hb
    have g1 := hk hp
    rw [mem_closedBall,dist_eq_norm] at g1
    have g2 := (Tensor.abs_apply_le (p - c k) a).trans g1
    have g3 : (p - c k) a = p a - c k a := rfl
    rw [g3] at g2
    have g4 := abs_sub_le (u a) (p a) (c k a)
    simp only [δ]
    linarith [ha k]⟩
  have hbox {K : ℕ} (hK : (L:ℝ) ≤ K) : closedBall u (3 / 2 * δ) ⊆ ball 0 K := fun x hx => by
    rw [mem_closedBall,dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    simp only [δ] at hx
    linarith [norm_le_norm_sub_add x u]
  have T3 := hn.split (s := s) (u := u) (c := c) (L := L) (L' := L') (M := M) (ε := 4 * e) hW₁ hδ
    (by positivity) hM0 (by linarith) (fun k x hx => by
      rw [mem_closedBall,dist_eq_norm] at hx
      rw [mem_closedBall_zero_iff]
      linarith [norm_le_norm_sub_add x (c k),hc k,(Nat.cast_nonneg L : (0:ℝ) ≤ L)])
    (fun k l hkl => hball hkl (by linarith))
    (fun b hb => (hin b hb).imp fun k hk => hk.trans (closedBall_subset_ball (by linarith)))
    (hbox le_rfl) (hbox hLL'.le) (fun k => by linarith [hc k]) (fun k => by linarith [hc k])
  have T4 (k : Fin n) := well_change (s := s) (p := c k) (ε := 4 * e) (ε' := ε') (L := L) hn hW₁
    (by positivity) (by linarith) (by linarith [hc k]) fun b hb => by
      obtain ⟨l,hl⟩ := hin b hb
      refine disjoint_left.mpr fun x hx hy => ?_
      have g1 := hl hy
      by_cases hkl : k = l
      · subst hkl
        rw [mem_closedBall,dist_eq_norm] at g1
        linarith [hx.1]
      · exact disjoint_left.mp (hball hkl (by linarith : 3 / 2 * ε' + 3 / 2 * e ≤ 4 * r))
          (by rw [mem_closedBall,dist_eq_norm]; exact hx.2) g1
  have T5 (k : Fin n) : Tendsto (fun R => read i j ν (.well s L ε' (c k) :: W₁) R -
      read i j ν (.well s L ε' (c k) :: W) R) atTop (𝓝 0) := by
    refine (room (V := [.well s L ε' (c k)]) ⟨?_,List.pairwise_singleton _ _⟩
      (List.Sublist.refl _) ?_).change hn (hee _) (hεε _)
    · intro b hb
      rw [List.mem_singleton.mp hb]
      exact well_regular (by linarith) (by linarith [hc k])
    · intro b hb l _
      rw [List.mem_singleton.mp hb]
      refine disjoint_left.mpr fun x hx hy => ?_
      have g1 := well_region (by linarith) (c k) hx
      by_cases hkl : k = l
      · subst hkl
        rw [mem_closedBall,dist_eq_norm] at hy
        linarith [g1.1]
      · exact disjoint_left.mp (hball hkl (by linarith : 3 / 2 * ε' + 3 / 2 * ε ≤ 4 * r))
          (by rw [mem_closedBall,dist_eq_norm]; exact g1.2) hy
  have T6 (k : Fin n) : Tendsto (fun R =>
      read i j ν (.wave s L' (remnant δ (4 * e) u (c k)) :: W₁) R -
        read i j ν (.wave s L' (remnant δ (4 * e) u (c k)) :: (rest k ++ (κ k).pieces L e (c k))) R)
      atTop (𝓝 0) := by
    have hreg : tsupport (remnant δ (4 * e) u (c k)) ⊆ {x | 4 * e ≤ ‖x - c k‖ ∧
        ‖x - c k‖ ≤ 3 / 2 * (4 * e)} := near_region (d := r) hδ (by positivity)
          (by simp only [δ]; linarith) fun x hx => by
      have g1 := norm_sub_le_norm_sub_add_norm_sub u x (c k)
      rw [norm_sub_rev u x] at g1
      linarith [hdu k]
    have hnr : (Piece.wave s L' (remnant δ (4 * e) u (c k))).Regular := by
      refine ⟨continuous_near hδ _ _ _,.of_support_subset_isCompact
        (isCompact_closedBall (c k) (3 / 2 * (4 * e))) fun x hx => ?_,fun x hx => ?_⟩
      · rw [mem_closedBall,dist_eq_norm]
        exact (hreg (subset_closure hx)).2
      · rw [mem_ball_zero_iff]
        linarith [(hreg hx).2,norm_le_norm_sub_add x (c k),hc k]
    have hV : Clear ([Piece.wave s L' (remnant δ (4 * e) u (c k))] ++ (κ k).pieces L e (c k)) := by
      refine Clear.append ⟨by simpa using hnr,List.pairwise_singleton _ _⟩
        (Kind.clear he (by linarith [hc k]) _) fun b hb b' hb' => ?_
      rw [List.mem_singleton.mp hb]
      refine disjoint_left.mpr fun x hx hy => ?_
      have g1 := Kind.inside he L (κ k) b' hb' hy
      rw [mem_closedBall,dist_eq_norm] at g1
      linarith [(hreg hx).1]
    have g0 := (room hV List.erase_sublist (by
      intro b hb l hl
      have hkl : k ≠ l := (((List.nodup_finRange n).mem_erase_iff.mp hl).1).symm
      refine (hball hkl (by linarith : 3 / 2 * (4 * e) + 3 / 2 * ε ≤ 4 * r)).mono_left ?_
      rcases List.mem_append.mp hb with hb | hb
      · rw [List.mem_singleton.mp hb]
        intro x hx
        rw [mem_closedBall,dist_eq_norm]
        exact (hreg hx).2
      · exact (Kind.inside he L (κ k) b hb).trans (closedBall_subset_closedBall (by linarith)))).change
        (κ := κ) (e := fun _ => e) (e' := fun _ => ε) hn (hee _) (hεε _)
    refine g0.congr fun R => ?_
    congr 1
    · refine read_perm ?_
      have g1 : (content L (fun _ => e) c κ (k :: (List.finRange n).erase k)).Perm W₁ :=
        (List.perm_cons_erase (List.mem_finRange k)).symm.flatMap_right _
      exact g1.cons _
    · exact read_perm (List.perm_append_comm.cons _)
  -- the sum of all changes
  have T := ((T1.add T2).add T3).add (tendsto_finsetSum Finset.univ fun k _ =>
    (((T4 k).add (T5 k)).const_mul ‖u - c k‖⁻¹).add (T6 k))
  simp only [add_zero,mul_zero,Finset.sum_const_zero] at T
  filter_upwards [Metric.tendsto_nhds.mp T (η / 3) (by positivity),
    hfar M s L' hM2 hML hMu,eventually_all.mpr fun k =>
      hnear k e s L L' he he1 (by linarith)] with R g1 g2 g3
  rw [dist_zero_right,Real.norm_eq_abs] at g1 ⊢
  have g4 : |∑ k, read i j ν (.wave s L' (remnant δ (4 * e) u (c k)) ::
      (rest k ++ (κ k).pieces L e (c k))) R| ≤ (∑ k, C k) * e ^ (1/4 : ℝ) := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => g3 k)
  have g5 (k : Fin n) : source δ (c k - u) = ‖u - c k‖⁻¹ := by
    rw [source_eq hδ (by rw [norm_sub_rev]; simp only [δ]; linarith [hdu k]),norm_sub_rev]
  simp only [g5,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_add,mul_sub] at g1
  change |read i j ν (.spot s u :: W) R -
    ∑ k, ‖u - c k‖⁻¹ * read i j ν (.well s L ε' (c k) :: W) R| < η
  rw [abs_lt] at g1 ⊢
  rw [abs_le] at g2 g4
  constructor <;> linarith [g1.1,g1.2,g2.1,g2.2,g4.1,g4.2]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
