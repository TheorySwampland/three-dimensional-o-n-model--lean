module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Close

/-! The inequality of tensor/star.md, item 9 of decay-vanish.md, section four. The number `M` of
labels at each double label is large and the distance `η` of the coefficients from the imaginary
axis is small. The exclusion of labels of the same sign is not used, because only words of total
charge zero remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {L m : ℕ}
  {p : Space} {q : Fin m → Space} {r ε : ℝ}

/-- A word of base points in the double limit, with its pieces in any order. -/
theorem reading_word (hn : Null i j ν) {T : List Cell} (h0 : ∀ x ∈ T, x.rank = 0) (hε : 0 < ε)
    (hr : 2 * ε ≤ r) (hT : T.Pairwise fun x y => Apart r x.base y.base)
    (hL : ∀ x ∈ T, ‖x.base‖ + r < L) {W : List Piece}
    (hW : (T.flatMap fun x => x.kind.pieces L ε x.base).Perm W) :
    Tendsto (fun x => read i j ν W x.2 - reading i j ν L T x) near (𝓝 0) := by
  have h1 : place T 0 = T.map fun x => (x.base,x.kind) := List.map_congr_left fun x hx => by
    rw [point_zero (h0 x hx)]
  have hV : Placed L r (place T 0) := by
    rw [h1]
    refine ⟨List.pairwise_map.mpr hT,fun v hv => ?_⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact hL x hx
  have h2 := (reading_base (i := i) (j := j) hn h0 hε hr hV).neg
  rw [neg_zero] at h2
  refine h2.congr fun x => ?_
  rw [neg_sub,h1,spell,List.flatMap_map,read_perm hW]

/-- The inequality of tensor/star.md. -/
theorem star_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (he : Expansion i j ν)
    (hn : Null i j ν) (hc : Constant i j ν) (hp : Positive i j ν) (hb : Bounded i j ν) :
    Star i j ν := by
  intro m p q ω r ε L hε hr hg hpL hqL η₀ hη₀
  have H : Rule i j ν := ⟨he,hn,hc,hp,hb⟩
  have hr0 : 0 < r := by linarith
  let E (k : Fin m) := reading i j ν L [⟨q k,0,.residue true false⟩,⟨p,0,.residue false true⟩]
  let K (k : Fin m) := reading i j ν L [⟨q k,0,.double false⟩,⟨p,0,.double true⟩]
  let B (k l : Fin m) := reading i j ν L
    [⟨q l,0,.residue true false⟩,⟨q k,0,.residue true false⟩,⟨p,0,.double true⟩]
  have hpl : ‖p‖ < L := by linarith
  have hql (k : Fin m) : ‖q k‖ < L := by linarith [hqL k]
  have ht2 (k : Fin m) (κ κ' : Kind) := reading_tame he hn hc hp hb
    (good_pair (hg.1 k).symm (hql k) hpl κ κ')
  have tE (k : Fin m) : Tame (E k) := ht2 k _ _
  have tK (k : Fin m) : Tame (K k) := ht2 k _ _
  have tB (k l : Fin m) (hkl : k < l) : Tame (B k l) := by
    refine reading_tame he hn hc hp hb (T := [_,_,_]) ?_
    obtain ⟨h1,h2,⟨a,ha⟩,h3⟩ := hg
    refine ⟨?_,by simp,fun x hx _ => ?_,?_⟩
    · simp [(h2 l k hkl.ne').1,(h1 l).1.symm,(h1 k).1.symm]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      · obtain ⟨d,hd,hd'⟩ := h3 l
        refine ⟨d,fun y hy _ hb => ?_⟩
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact absurd rfl hb
        · exact hd' k hkl.ne
        · exact hd
      · obtain ⟨d,hd,hd'⟩ := h3 k
        refine ⟨d,fun y hy _ hb => ?_⟩
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact hd' l hkl.ne'
        · exact absurd rfl hb
        · exact hd
      · refine ⟨a,fun y hy _ hb => ?_⟩
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact ha l
        · exact ha k
        · exact absurd rfl hb
    · simp [hpl,hql]
  have hi := coefficient_inv hp
  let S := ∑ k, ω k * ‖p - q k‖⁻¹
  -- The bounds which do not depend on the number of labels.
  have b1 := (Tame.sum Finset.univ fun k _ => (tE k).mul hi).bound
  have b2 := (Tame.sum Finset.univ fun k _ => (tK k).mul hi).bound
  have b3 := (Tame.sum Finset.univ fun k _ => Tame.sum Finset.univ fun l _ =>
    show Tame fun x => if k < l then B k l x * ((coefficient i j ν x.2)⁻¹ *
      (coefficient i j ν x.2)⁻¹) else 0 by
      split_ifs with hkl
      · exact (tB k l hkl).mul (hi.mul hi)
      · exact real_tame 0).bound
  have b4 := ((((real_tame (2 * S)).mul (Tame.sum Finset.univ fun k _ =>
    ((tE k).mul hi).mul (real_tame (ω k))))).add ((real_tame (-1)).mul
      (Tame.sum Finset.univ fun k _ => Tame.sum Finset.univ fun l _ =>
        show Tame fun x => if k < l then B k l x * ((coefficient i j ν x.2)⁻¹ *
          (coefficient i j ν x.2)⁻¹) * (ω k * ω l) else 0 by
          split_ifs with hkl
          · exact ((tB k l hkl).mul (hi.mul hi)).mul (real_tame _)
          · exact real_tame 0))).bound
  obtain ⟨M₁,hM₁,b1⟩ := b1
  obtain ⟨M₂,hM₂,b2⟩ := b2
  obtain ⟨M₃,hM₃,b3⟩ := b3
  obtain ⟨M₄,hM₄,b4⟩ := b4
  obtain ⟨α₀,α₁,hα,b5⟩ := hp
  let C := |α₁| + 2 * M₁ + 2 * M₂ + 4 * M₃
  have hC : 0 ≤ C := by positivity
  let η := Real.sqrt (η₀ / (4 * (C + 1)))
  have hη2 : η ^ 2 = η₀ / (4 * (C + 1)) := Real.sq_sqrt (by positivity)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hηC : η ^ 2 * C ≤ η₀ / 4 := by
    rw [hη2,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨n,hn1⟩ := exists_nat_gt (4 * M₄ / η₀)
  let M := n + 2
  let c : ℝ := 1 - 1 / (M : ℝ)
  have hMc : (M : ℝ) = n + 2 := by simp [M]
  have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
  have hc1 : 1 / 2 ≤ c := by
    have : 1 / (M : ℝ) ≤ 1 / 2 := by
      rw [hMc]
      gcongr
      linarith
    simp only [c]
    linarith
  have hc0 : 0 < c := by linarith
  have hc2 : c ≤ 1 := by
    have : 0 ≤ 1 / (M : ℝ) := by positivity
    simp only [c]
    linarith
  have hc3 : (c⁻¹ - 1) * M₄ ≤ η₀ / 4 := by
    have h1 : c⁻¹ - 1 = 1 / (n + 1) := by
      simp only [c,hMc]
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h4 : 1 - 1 / ((n : ℝ) + 2) = (n + 1) / (n + 2) := by
        field_simp
        ring
      rw [h4,inv_div]
      field_simp
      ring
    rw [h1,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ hη₀] at hn1
    nlinarith
  have h1 := fan_bound (M := M) (c := c) h hij H hr0 hg hpL hqL (by omega) rfl hη ω
    (show 0 < η₀ / 4 by positivity)
  -- The passage to the readings at the fixed scale.
  have dE (k : Fin m) := reading_word (i := i) (j := j) (L := L) hn
    (T := [⟨q k,0,.residue true false⟩,⟨p,0,.residue false true⟩]) (by simp) hε hr
    (by simpa using (hg.1 k).symm) (by simp [hpL,hqL k])
    (W := taken true L ε p ++ taken false L ε (q k)) (List.perm_append_comm
      (l₁ := [Piece.well true L ε (q k),Piece.pole false (q k)])
      (l₂ := [Piece.well false L ε p,Piece.pole true p]))
  have dK (k : Fin m) := reading_word (i := i) (j := j) (L := L) hn
    (T := [⟨q k,0,.double false⟩,⟨p,0,.double true⟩]) (by simp) hε hr
    (by simpa using (hg.1 k).symm) (by simp [hpL,hqL k])
    (W := [.pole true p,.pole false (q k)]) (List.Perm.swap _ _ _)
  have dB (k l : Fin m) (hkl : k < l) := reading_word (i := i) (j := j) (L := L) hn
    (T := [⟨q l,0,.residue true false⟩,⟨q k,0,.residue true false⟩,⟨p,0,.double true⟩])
    (by simp) hε hr (by simp [hg.2.1 l k hkl.ne',(hg.1 l).symm,(hg.1 k).symm])
    (by simp [hpL,hqL])
    (W := .pole true p :: (taken false L ε (q k) ++ taken false L ε (q l))) (by
      have h2 := (List.perm_append_singleton (Piece.pole true p)
        [Piece.well true L ε (q k),Piece.pole false (q k)]).append_right
          [Piece.well true L ε (q l),Piece.pole false (q l)]
      exact (List.perm_append_comm (l₁ := [Piece.well true L ε (q l),Piece.pole false (q l)])
        (l₂ := [Piece.well true L ε (q k),Piece.pole false (q k),Piece.pole true p])).trans h2)
  have h2 := quad_close (i := i) (j := j) (ν := ν) ⟨α₀,α₁,hα,b5⟩ dE dK dB (-2 * S) ω
  refine near_eventually ?_
  filter_upwards [h1,b1,b2,b3,b4,near_snd.eventually b5,
    h2.eventually (gt_mem_nhds (show 0 < η₀ / 4 by positivity))] with x g1 g2 g3 g4 g5 g6 g7
  have hα' : 0 < coefficient i j ν x.2 := hα.trans_le g6.1
  rw [upper_re] at g1
  have g8 := quad_one hα' hc1 hc2 (fun k => E k x) (fun k => K k x) fun k l => B k l x
  have g9 : quad (c * coefficient i j ν x.2) (fun k => E k x) (fun k => K k x)
      (fun k l => B k l x) 1 (fun _ => 1) ≤ C := by
    refine g8.trans ?_
    have := g6.2.trans (le_abs_self α₁)
    simp only [C]
    linarith
  have g10 := mul_le_mul_of_nonneg_left g9 (sq_nonneg η)
  have g11 := quad_change (S := S) hα'.ne' hc0.ne' (fun k => E k x) (fun k => K k x) ω
    fun k l => B k l x
  have g12 : quad (c * coefficient i j ν x.2) (fun k => E k x) (fun k => K k x)
      (fun k l => B k l x) (-(2 / c) * S) ω ≤ η₀ / 2 := by
    have g13 : -(η₀ / 4) ≤ η ^ 2 * quad (c * coefficient i j ν x.2) (fun k => E k x)
        (fun k => K k x) (fun k l => B k l x) 1 (fun _ => 1) - quad (c * coefficient i j ν x.2)
          (fun k => E k x) (fun k => K k x) (fun k l => B k l x) (-(2 / c) * S) ω := g1
    linarith
  have g14 : c * quad (c * coefficient i j ν x.2) (fun k => E k x) (fun k => K k x)
      (fun k l => B k l x) (-(2 / c) * S) ω ≤ η₀ / 2 :=
    (mul_le_mul_of_nonneg_left g12 hc0.le).trans (mul_le_of_le_one_left (by positivity) hc2)
  have g15 : (c⁻¹ - 1) * (2 * S * ∑ k, E k x / coefficient i j ν x.2 * ω k -
      ∑ k, ∑ l, if k < l then B k l x / coefficient i j ν x.2 ^ 2 * (ω k * ω l) else 0) ≤
        η₀ / 4 := by
    refine (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ((one_le_inv₀ hc0).mpr hc2))).trans hc3
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans g5)
    rw [neg_one_mul,← sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [sq,div_eq_mul_inv,mul_inv]
  rw [star_eq]
  change quad _ _ _ _ (-2 * S) ω ≤ η₀
  have g16 : quad (coefficient i j ν x.2)
      (fun k => read i j ν (taken true L ε p ++ taken false L ε (q k)) x.2)
      (fun k => read i j ν [.pole true p,.pole false (q k)] x.2)
      (fun k l => read i j ν (.pole true p :: (taken false L ε (q k) ++ taken false L ε (q l))) x.2)
      (-2 * S) ω - quad (coefficient i j ν x.2) (fun k => E k x) (fun k => K k x)
        (fun k l => B k l x) (-2 * S) ω < η₀ / 4 := g7
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
