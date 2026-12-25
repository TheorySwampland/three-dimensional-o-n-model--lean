module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Factor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Value

/-! Two ordinary labels at a double label, and one at an ordinary label, are constants, item 7
of the survey. The scale of the windows is changed to an arbitrarily small one, where the
observable is uncorrelated with the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem half_square {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    rate 1 false (e / 4) * rate 1 false (e / 4) = 4 / e ∧ rate 1 true (e / 4) = 4 / e := by
  have h1 : 0 < e / 4 := by positivity
  simp only [rate,ite_true,Bool.false_eq_true,ite_false]
  constructor
  · rw [← Real.rpow_add h1]
    norm_num
    rw [Real.rpow_neg_one,inv_div]
  · rw [min_eq_left (by linarith),Real.rpow_neg_one,inv_div]

theorem constant (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hb : Bounded i j ν) (hn : Null i j ν) (hp : Positive i j ν)
    (hs : Slab i j ν) : Constant i j ν := by
  obtain ⟨B,hB,hw⟩ := exists_well_weight
  have hreg {ε : ℝ} (hε : 0 < ε) (p : Space) (x : Space)
      (hx : x ∈ tsupport fun x => well ε (x - p)) := well_region hε p hx
  constructor
  · intro W p r ε ε' s s' t L hε h4 h2 hF hW hL
    have hr0 : 0 < r := by linarith
    have hfar := hF.far
    refine factor h hij hf hr hb hn hp hs hr0 hW hF (P := 64 * B ^ 2) (e₀ := min ε (1 / 16))
      (by positivity) (by positivity) (fun e => ![.well s L e p,.well s' L (4 * e) p,.pole t p])
      (fun e => ![B * e,B * (4 * e),1]) _ _ (fun e he => ?_) (fun e he => ?_) (fun e he => ?_)
      (fun e he he' => ?_) (fun e he he' => ?_) (fun e he he' => ?_)
    · have g1 : ∀ x ∈ tsupport (fun x => well e (x - p)), ∀ y ∈ tsupport (fun x => well (4 * e) (x - p)),
          e ≤ ‖x - y‖ := fun x hx y hy => by
        have g2 := (hreg he p x hx).2
        have g3 := (hreg (by positivity) p y hy).1
        have g4 := norm_sub_le_norm_sub_add_norm_sub y x p
        rw [norm_sub_rev y x] at g4
        linarith
      intro k l hkl
      fin_cases k <;> fin_cases l
      · exact absurd rfl hkl
      · exact g1
      · rintro x hx q rfl
        exact (hreg he _ x hx).1
      · intro x hx y hy
        rw [norm_sub_rev]
        exact g1 y hy x hx
      · exact absurd rfl hkl
      · rintro x hx q rfl
        linarith [(hreg (by positivity) _ x hx).1]
      · rintro x rfl q hq
        rw [norm_sub_rev]
        exact (hreg he _ q hq).1
      · rintro x rfl q hq
        rw [norm_sub_rev]
        linarith [(hreg (by positivity) _ q hq).1]
      · exact absurd rfl hkl
    · intro k
      fin_cases k
      · intro x hx
        linarith [(hreg he p x hx).2]
      · intro x hx
        linarith [(hreg (by positivity) p x hx).2]
      · rintro x rfl
        rw [sub_self,norm_zero]
        positivity
    · intro k
      fin_cases k
      · exact ⟨(mul_pos hB he).le,hw e s L p he⟩
      · exact ⟨(mul_pos hB (by positivity : 0 < 4 * e)).le,hw (4 * e) s' L p (by positivity)⟩
      · exact ⟨zero_le_one,.of_forall fun R => le_rfl⟩
    · obtain ⟨g1,g2⟩ := half_square he ((he'.trans (min_le_right _ _)).trans (by norm_num))
      rw [Shape.price,Fin.prod_univ_three]
      change B * e * rate 1 false (e / 4) * (B * (4 * e) * rate 1 false (e / 4)) *
        (1 * rate 1 true (e / 4)) ≤ _
      rw [show B * e * rate 1 false (e / 4) * (B * (4 * e) * rate 1 false (e / 4)) *
        (1 * rate 1 true (e / 4)) = 4 * B ^ 2 * e ^ 2 * (rate 1 false (e / 4) * rate 1 false (e / 4)) *
          rate 1 true (e / 4) by ring,g1,g2]
      refine le_of_eq ?_
      field_simp
      norm_num
    · have he1 : e ≤ ε := he'.trans (min_le_left _ _)
      have he2 : e ≤ 1 / 16 := he'.trans (min_le_right _ _)
      change Tendsto (fun R => read i j ν [.well s L e p,.well s' L (4 * e) p,.pole t p] R - _) _ _
      by_cases hc : s = !t ∧ s' = !t
      · obtain ⟨rfl,rfl⟩ := hc
        simp only [and_self,ite_true]
        have g1 := coefficient_at (p := p) (L := L) h hb hn he he2 (by linarith)
        cases t
        · exact g1
        · refine g1.congr fun R => ?_
          congr 1
          exact (mean_flip R ([Piece.well true L e p,.well true L (4 * e) p,.pole false p].map
            (Piece.atom R))).symm
      · simp only [hc,ite_false,sub_zero]
        refine tendsto_const_nhds.congr fun R => (mean_neutral h hij ?_).symm
        revert hc
        cases s <;> cases s' <;> cases t <;> simp [total,Atom.charge,Piece.well,Piece.atom]
    · have he1 : e ≤ ε := he'.trans (min_le_left _ _)
      have hpole {x : Space} (hx : x ∈ (Piece.pole t p).region) : ‖x - p‖ = 0 := by
        rw [show x = p from hx,sub_self,norm_zero]
      have hc (ε₁ : ℝ) (h0 : 0 < ε₁) (h3 : 2 * ε₁ ≤ r) (s₁ : Bool) :
          Clear (.well s₁ L ε₁ p :: .pole t p :: W) := by
        refine (Kind.clear (p := p) (L := L) h0 (by linarith) (.residue s₁ t)).append hW
          fun b hb' b' hb'' => disjoint_left.mpr fun x hx hx' => ?_
        have g1 := Kind.inside h0 L (.residue s₁ t) b hb' hx
        rw [mem_closedBall,dist_eq_norm] at g1
        linarith [hfar b' hb'' x hx']
      have g1 := well_change (s := s) (p := p) (ε := e) (ε' := ε) (L := L) hn (hc ε' (by linarith) h2 s')
        he he1 (by linarith) fun b hb' => disjoint_left.mpr fun x hx hx' => by
          have g2 := hx.1
          have g3 := hx.2
          rcases List.mem_cons.mp hb' with rfl | hb'
          · linarith [(hreg (by linarith) p x hx').1]
          rcases List.mem_cons.mp hb' with rfl | hb'
          · linarith [hpole hx']
          · linarith [hfar b hb' x hx']
      have g2 := well_change (s := s') (p := p) (ε := 4 * e) (ε' := ε') (L := L) hn
        (hc e he (by linarith) s) (by positivity) (by linarith) (by linarith) fun b hb' =>
          disjoint_left.mpr fun x hx hx' => by
          have g2 := hx.1
          have g3 := hx.2
          rcases List.mem_cons.mp hb' with rfl | hb'
          · linarith [(hreg he p x hx').2]
          rcases List.mem_cons.mp hb' with rfl | hb'
          · linarith [hpole hx']
          · linarith [hfar b hb' x hx']
      have g3 := (g1.add g2).neg
      rw [add_zero,neg_zero] at g3
      refine g3.congr fun R => ?_
      change _ = read i j ν (.well s L ε p :: .well s' L ε' p :: .pole t p :: W) R -
        read i j ν (.well s L e p :: .well s' L (4 * e) p :: .pole t p :: W) R
      rw [read_perm (V := .well s' L ε' p :: .well s L e p :: .pole t p :: W)
        (List.Perm.swap _ _ _),read_perm (V := .well s' L (4 * e) p :: .well s L e p :: .pole t p :: W)
        (List.Perm.swap _ _ _)]
      ring
  · intro W p r ε s t L hε h2 hF hW hL
    have hr0 : 0 < r := by linarith
    have hfar := hF.far
    refine factor h hij hf hr hb hn hp hs hr0 hW hF (P := 4 * B) (e₀ := min ε 1)
      (by positivity) (by positivity) (fun e => ![.well s L e p,.spot t p])
      (fun e => ![B * e,1]) _ _ (fun e he => ?_) (fun e he => ?_) (fun e he => ?_)
      (fun e he he' => ?_) (fun e he he' => ?_) (fun e he he' => ?_)
    · intro k l hkl
      fin_cases k <;> fin_cases l
      · exact absurd rfl hkl
      · rintro x hx q rfl
        exact (hreg he _ x hx).1
      · rintro x rfl q hq
        rw [norm_sub_rev]
        exact (hreg he _ q hq).1
      · exact absurd rfl hkl
    · intro k
      fin_cases k
      · intro x hx
        linarith [(hreg he p x hx).2]
      · rintro x rfl
        rw [sub_self,norm_zero]
        positivity
    · intro k
      fin_cases k
      · exact ⟨(mul_pos hB he).le,hw e s L p he⟩
      · exact ⟨zero_le_one,.of_forall fun R => by simp [Piece.atom,Atom.weight]⟩
    · obtain ⟨g1,-⟩ := half_square he (he'.trans (min_le_right _ _))
      rw [Shape.price,Fin.prod_univ_two]
      change B * e * rate 1 false (e / 4) * (1 * rate 1 false (e / 4)) ≤ _
      rw [show B * e * rate 1 false (e / 4) * (1 * rate 1 false (e / 4)) =
        B * e * (rate 1 false (e / 4) * rate 1 false (e / 4)) by ring,g1]
      refine le_of_eq ?_
      field_simp
    · have he1 : e ≤ ε := he'.trans (min_le_left _ _)
      change Tendsto (fun R => read i j ν [.well s L e p,.spot t p] R - _) _ _
      by_cases hc : s = !t
      · have ht : t = !s := by rw [hc,Bool.not_not]
        simp only [hc,ite_true]
        have g1 := (single_at (p := p) (L := L) h hij hf he (by linarith) s).sub_const 1
        rw [sub_self] at g1
        rw [← ht,hc] at g1
        exact g1
      · simp only [hc,ite_false,sub_zero]
        refine tendsto_const_nhds.congr fun R => (mean_neutral h hij ?_).symm
        revert hc
        cases s <;> cases t <;> simp [total,Atom.charge,Piece.well,Piece.atom]
    · have he1 : e ≤ ε := he'.trans (min_le_left _ _)
      have hspot {x : Space} (hx : x ∈ (Piece.spot t p).region) : ‖x - p‖ = 0 := by
        rw [show x = p from hx,sub_self,norm_zero]
      have hc : Clear (.spot t p :: W) := by
        refine (Clear.append (V := [.spot t p]) ⟨by simp [Piece.Regular],List.pairwise_singleton _ _⟩
          hW fun b hb' b' hb'' => disjoint_left.mpr fun x hx hx' => ?_)
        rw [List.mem_singleton.mp hb'] at hx
        linarith [hspot hx,hfar b' hb'' x hx']
      have g1 := (well_change (s := s) (p := p) (ε := e) (ε' := ε) (L := L) hn hc
        he he1 (by linarith) fun b hb' => disjoint_left.mpr fun x hx hx' => by
          have g2 := hx.1
          have g3 := hx.2
          rcases List.mem_cons.mp hb' with rfl | hb'
          · linarith [hspot hx']
          · linarith [hfar b hb' x hx']).neg
      rw [neg_zero] at g1
      refine g1.congr fun R => ?_
      rw [neg_sub]
      rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
