module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Move
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Shift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Positive.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Real

/-! The means of the two observables at one point: two ordinary labels at a double label give
the coefficient, wherever the point is, and an ordinary label at an ordinary one gives one,
item 7 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {e : ℝ} {p : Space} {L : ℕ}

theorem Near.mono {K K' : ℝ} {R : ℕ} {a : Atom} {c : Piece} (h : Near K R a c) (hK : K ≤ K') :
    Near K' R a c := ⟨h.1.trans hK,h.2⟩

/-- The lattice translation which moves the point `p` to the origin. -/
private theorem carries_origin {R : ℕ} (hR : 1 ≤ R) (p : Space) :
    Carries R (Equiv.addLeft (-corner R p)) p 0 := by
  intro x
  have h1 : point R (Equiv.addLeft (-corner R p) x) - 0 - (point R x - p) =
      -(point R (corner R p) - p) := by
    ext l
    simp only [Equiv.coe_addLeft,PiLp.sub_apply,PiLp.neg_apply,PiLp.zero_apply,Tensor.point_apply,
      Pi.add_apply,Pi.neg_apply]
    push_cast
    ring
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [h1,norm_neg]
  exact (norm_corner_le hR p).trans (by gcongr; norm_num)

private theorem near_moved {R : ℕ} (hR : 1 ≤ R) {K : ℝ} {s : Bool} {L' : ℕ}
    (hK : ((Piece.well s L e p).atom R).weight ≤ K) :
    Near K R (.wave s ((sample R L fun x => well e (x - p)).mapDomain
      (Equiv.addLeft (-corner R p)))) (.well s L' e 0) := by
  refine ⟨(weight_push _ (.wave s _)).trans hK,fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := region_push (a := .wave s (sample R L fun x => well e (x - p)))
    (θ := Equiv.addLeft (-corner R p)) hx
  have h1 : well e (point R y - p) ≠ 0 := by
    intro h0
    refine (Finsupp.mem_support_iff.mp hy) ?_
    rw [sample_apply]
    split_ifs
    · rw [h0,zero_div]
    · rfl
  refine ⟨point R y - p,subset_closure (by
    rw [Function.mem_support,sub_zero]
    exact h1),?_⟩
  have h2 : point R (Equiv.addLeft (-corner R p) y) - (point R y - p) =
      -(point R (corner R p) - p) := by
    ext l
    simp only [Equiv.coe_addLeft,PiLp.sub_apply,PiLp.neg_apply,Tensor.point_apply,
      Pi.add_apply,Pi.neg_apply]
    push_cast
    ring
  rw [h2,norm_neg]
  exact (norm_corner_le hR p).trans (by gcongr; norm_num)

/-- Two ordinary labels at a double label at any point. -/
theorem coefficient_at (h : Threshold.BoundaryState β ν) (hb : Bounded i j ν) (hn : Null i j ν)
    (he : 0 < e) (he' : e ≤ 1 / 16) (hL : ‖p‖ + 8 * e < L) :
    Tendsto (fun R => read i j ν [.well true L e p,.well true L (4 * e) p,.pole false p] R -
      2 * coefficient i j ν R) atTop (𝓝 0) := by
  have h1 := coefficient_scale hn he he' (L := 1) le_rfl
  have h0 : ‖(0 : Space)‖ = 0 := norm_zero
  have hreg (s : Bool) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) : (Piece.well s 1 ε 0).Regular :=
    well_regular hε (by rw [h0]; push_cast; linarith)
  have hclear : Clear [.well true 1 e 0,.well true 1 (4 * e) 0,.pole false 0] := by
    have g1 := Kind.clear (p := 0) (L := 1) (by positivity : 0 < 4 * e)
      (by rw [h0]; push_cast; linarith) (.residue true false)
    refine ⟨fun a ha => ?_,List.pairwise_cons.mpr ⟨fun b hb' => ?_,g1.2⟩⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hreg true he (by linarith)
      · exact g1.1 a ha
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb'
      refine disjoint_left.mpr fun x hx hx' => ?_
      have g2 := well_region he 0 hx
      rcases hb' with rfl | rfl
      · have g3 := well_region (by positivity : 0 < 4 * e) 0 hx'
        linarith [g2.2,g3.1]
      · have g3 := g2.1
        rw [show x = 0 from hx',sub_self,norm_zero] at g3
        linarith
  obtain ⟨K₁,hK₁⟩ := near_atom hclear.1
  obtain ⟨K₂,hK₂⟩ := near_atom (W := [.well true L e p,.well true L (4 * e) p]) fun c hc => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact well_regular he (by linarith)
    · exact well_regular (by positivity) (by linarith)
  set K := max (max K₁ K₂) 1
  have hK1 : K₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : K₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨M,hM,h2⟩ := swap_small (W := []) (c := .well true 1 e 0)
    (W' := [.well true 1 (4 * e) 0,.pole false 0]) hb hclear K (le_max_right _ _)
  obtain ⟨M',hM',h3⟩ := swap_small (W := [.well true 1 e 0]) (c := .well true 1 (4 * e) 0)
    (W' := [.pole false 0]) hb hclear K (le_max_right _ _)
  have h4 : Tendsto (fun R => read i j ν [.well true L e p,.well true L (4 * e) p,.pole false p] R -
      read i j ν [.well true 1 e 0,.well true 1 (4 * e) 0,.pole false 0] R) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    have hη' : 0 < η / (2 * (M + M')) := by positivity
    filter_upwards [h2,h3,window_move he L 1 hη',
      window_move (by positivity : 0 < 4 * e) L 1 hη',eventually_ge_atTop 1] with R g2 g3 m1 m2 hR
    let θ : Equiv.Perm Site := Equiv.addLeft (-corner R p)
    let v (ε : ℝ) : Site →₀ ℝ := (sample R L fun x => well ε (x - p)).mapDomain θ
    let v₀ (ε : ℝ) : Site →₀ ℝ := sample R 1 fun x => well ε (x - 0)
    have g4 : read i j ν [.well true L e p,.well true L (4 * e) p,.pole false p] R =
        mean i j ν R [.wave true (v e),.wave true (v (4 * e)),.pole false 0] := by
      rw [read,← mean_push h.stationary _ (-corner R p)]
      simp only [List.map_cons,List.map_nil,Piece.well,Piece.atom,Atom.push,neg_add_cancel]
      rfl
    have g5 : read i j ν [.well true 1 e 0,.well true 1 (4 * e) 0,.pole false 0] R =
        mean i j ν R [.wave true (v₀ e),.wave true (v₀ (4 * e)),.pole false 0] := by
      simp only [read,List.map_cons,List.map_nil,Piece.well,Piece.atom,corner_zero]
      rfl
    have nn (c : Piece) (hc : c ∈ [Piece.well true 1 e 0,.well true 1 (4 * e) 0,.pole false 0]) :
        Near K R (c.atom R) c := (hK₁ R hR c hc).mono hK1
    have n1 : Near K R (.wave true (v₀ e)) (.well true 1 e 0) :=
      nn (.well true 1 e 0) (by simp)
    have n2 : Near K R (.wave true (v₀ (4 * e))) (.well true 1 (4 * e) 0) :=
      nn (.well true 1 (4 * e) 0) (by simp)
    have n3 : Near K R (.pole false 0) (.pole false 0) := by
      have := nn (.pole false 0) (by simp)
      rwa [Piece.atom,corner_zero] at this
    have n4 : Near K R (.wave true (v e)) (.well true 1 e 0) :=
      near_moved hR (((hK₂ R hR _ (by simp)).1).trans hK2)
    have n5 : Near K R (.wave true (v (4 * e))) (.well true 1 (4 * e) 0) :=
      near_moved hR (((hK₂ R hR _ (by simp)).1).trans hK2)
    have m3 := m1 p 0 θ true (by linarith) (by rw [h0]; push_cast; linarith) (carries_origin hR p)
    have m4 := m2 p 0 θ true (by linarith) (by rw [h0]; push_cast; linarith) (carries_origin hR p)
    have s1 := g2 [] [.wave true (v (4 * e)),.pole false 0] true (v e) (v₀ e) .nil
      (.cons n5 (.cons n3 .nil)) n4 n1
    have s2 := g3 [.wave true (v₀ e)] [.pole false 0] true (v (4 * e)) (v₀ (4 * e))
      (.cons n1 .nil) (.cons n3 .nil) n5 n2
    simp only [List.nil_append,List.cons_append] at s1 s2
    rw [dist_zero_right,Real.norm_eq_abs,g4,g5]
    have s3 := s1.trans (mul_le_mul_of_nonneg_left m3 hM.le)
    have s4 := s2.trans (mul_le_mul_of_nonneg_left m4 hM'.le)
    refine (abs_sub_le _ (mean i j ν R [.wave true (v₀ e),.wave true (v (4 * e)),.pole false 0])
      _).trans_lt ((add_le_add s3 s4).trans_lt ?_)
    have : M * (η / (2 * (M + M'))) + M' * (η / (2 * (M + M'))) = η / 2 := by field_simp
    linarith
  have h5 := h4.add h1
  rw [add_zero] at h5
  refine h5.congr fun R => ?_
  rw [read_perm (V := [.well true 1 (4 * e) 0,.well true 1 e 0,.pole false 0])
    (List.Perm.swap _ _ _)]
  ring

/-- Two opposite ordinary labels. -/
theorem mean_site (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (s : Bool) (x y : Site) :
    mean i j ν R [.site s x,.site (!s) y] = charge i j 1 ν (y - x) / axial i j ν R := by
  have p := Growth.profile h hij
  have hg : ((√(axial i j ν R) : ℝ) : ℂ) * ((√(axial i j ν R) : ℝ) : ℂ) =
      ((axial i j ν R : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (p.pos _).le]
  have h1 (u v : Site) : (∫ σ, coord i j (σ u) * conj (coord i j (σ v)) /
      ((axial i j ν R : ℝ) : ℂ) ∂ν.toMeasure).re = charge i j 1 ν (v - u) / axial i j ν R := by
    rw [integral_div,Complex.div_ofReal_re,← Growth.table_pair h.stationary u v]
    simp only [Growth.table,Growth.labels,Multiset.map_singleton,Multiset.prod_singleton]
  have h2 (σ : SpinConfiguration N) (x : Site) (s : Bool) :
      (Atom.site s x).value i j ν R σ = signed s (coord i j (σ x)) / (√(axial i j ν R) : ℂ) := by
    rw [Atom.site,Atom.value,Finsupp.sum_single_index (by simp),Complex.ofReal_one,one_mul]
  cases s
  · rw [← Growth.charge_neg h.stationary 1 (y - x),neg_sub,← h1 y x,mean]
    congr 2
    funext σ
    simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,h2,signed,
      Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
    rw [div_mul_div_comm,hg,mul_comm]
  · rw [← h1 x y,mean]
    congr 2
    funext σ
    simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,h2,signed,
      Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
    rw [div_mul_div_comm,hg]

/-- An ordinary label at the opposite ordinary label. -/
theorem single_at (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (he : 0 < e) (hL : ‖p‖ + 2 * e < L) (s : Bool) :
    Tendsto (read i j ν [.well s L e p,.spot (!s) p]) atTop (𝓝 1) := by
  obtain ⟨K,hK,hw⟩ := exists_well_bound
  let F (y x : Space) : ℝ := well e (x - p) * (max (e / 2) ‖x - y‖)⁻¹
  have hm (y x : Space) : 0 < max (e / 2) ‖x - y‖ := lt_max_of_lt_left (by positivity)
  have hF : Continuous fun q : Space × Space => F q.1 q.2 :=
    ((continuous_well e).comp (continuous_snd.sub continuous_const)).mul
      ((continuous_const.max (continuous_snd.sub continuous_fst).norm).inv₀ fun q => (hm q.1 q.2).ne')
  have hbd (y x : Space) : |F y x| ≤ K / e ^ 2 * (e / 2)⁻¹ := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr (hm y x))]
    exact mul_le_mul (hw e he _) (inv_anti₀ (by positivity) (le_max_left _ _))
      (inv_pos.mpr (hm y x)).le (by positivity)
  have hball := well_ball (p := p) he hL
  have hz (y x : Space) (hx : (L:ℝ) ≤ ‖x‖) : F y x = 0 := by
    have : well e (x - p) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => well e (x - p))
      fun h => hx.not_gt (mem_ball_zero_iff.mp (hball h))
    simp only [F,this,zero_mul]
  have hI : ∫ x, F p x = 1 := by
    have g1 (x : Space) : F p x = well e (x - p) * ‖x - p‖⁻¹ := by
      by_cases hx : well e (x - p) = 0
      · simp only [F,hx,zero_mul]
      · have : e ≤ ‖x - p‖ := by
          by_contra h0
          exact hx (well_eq_zero he (.inl (not_le.mp h0)))
        simp only [F,max_eq_right (by linarith : e / 2 ≤ ‖x - p‖)]
    simp only [g1]
    rw [integral_sub_right_eq_self (fun x : Space => well e x * ‖x‖⁻¹) p]
    have g2 := integral_well he 0
    simp only [sub_zero] at g2
    rw [g2,cap_one he (by rw [norm_zero]; exact he.le)]
  have hcor : Tendsto (fun R : ℕ => point R (corner R p)) atTop (𝓝 p) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun R hR => norm_corner_le hR p)
        (tendsto_const_div_atTop_nhds_zero_nat 2))
  have h1 := (Tensor.tendsto_corner hF hbd hz p).comp (tendsto_id.prodMk hcor)
  rw [hI] at h1
  obtain ⟨B,hB⟩ := near_atom (W := [.well s L e p]) (by simpa using well_regular he hL)
  have h2 : Tendsto (fun R => read i j ν [.well s L e p,.spot (!s) p] R -
      ∫ x, F (point R (corner R p)) (point R (corner R x))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    have hη' : 0 < η / (2 * (max B 1)) := by positivity
    filter_upwards [hf.newton (e / 2) (2 * e) _ (by positivity) hη',eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / e)] with R g1 hR hR2
    have hR' : (0:ℝ) < R := by exact_mod_cast hR
    have hRe : 2 / (R:ℝ) ≤ e / 2 := by
      rw [div_le_iff₀ hR']
      rw [div_le_iff₀ he] at hR2
      linarith
    have g2 : ∫ x, F (point R (corner R p)) (point R (corner R x)) =
        ∑ x ∈ box (L * R), F (point R (corner R p)) (point R x) / (R:ℝ) ^ 3 := by
      rw [← Finset.sum_div,Tensor.sum_eq_integral hR
        (f := fun x => F (point R (corner R p)) (point R x)) fun z hz' => ?_]
      · field_simp
      · refine hz _ _ ?_
        by_contra! g3
        refine hz' ?_
        rw [Pressure.box_mem_iff]
        intro l
        have g4 := ((Tensor.abs_apply_le (point R z) l).trans g3.le)
        rw [Tensor.point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hR',abs_le] at g4
        exact ⟨by exact_mod_cast g4.1,by exact_mod_cast g4.2⟩
    have g3 : (Piece.spot (!s) p).atom R = .site (!s) (corner R p) := rfl
    rw [dist_zero_right,Real.norm_eq_abs,Piece.well,read_wave_sum,g2,← Finset.sum_sub_distrib]
    simp only [List.map_cons,List.map_nil,g3,mean_site h hij]
    have g5 (x : Site) : |well e (point R x - p) / (R:ℝ) ^ 3 *
        (charge i j 1 ν (corner R p - x) / axial i j ν R) -
          F (point R (corner R p)) (point R x) / (R:ℝ) ^ 3| ≤
            |well e (point R x - p) / (R:ℝ) ^ 3| * (η / (2 * (max B 1))) := by
      by_cases hx : well e (point R x - p) = 0
      · simp only [F,hx,zero_mul,zero_div,sub_self,abs_zero,le_refl]
      · have g6 : e ≤ ‖point R x - p‖ ∧ ‖point R x - p‖ ≤ 3 / 2 * e := by
          by_contra h0
          refine hx (well_eq_zero he ?_)
          by_contra! h3
          exact h0 h3
        have g7 := norm_corner_le hR p
        have g8 := norm_sub_le_norm_sub_add_norm_sub (point R x) (point R (corner R p)) p
        have g9 := norm_sub_le_norm_sub_add_norm_sub (point R x) p (point R (corner R p))
        rw [norm_sub_rev p] at g9
        have g10 : ‖point R (corner R p - x)‖ = ‖point R x - point R (corner R p)‖ := by
          rw [Tensor.point_sub,norm_sub_rev]
        have g11 := g1 (corner R p - x) (by rw [g10]; linarith) (by rw [g10]; linarith)
        have g12 : F (point R (corner R p)) (point R x) =
            well e (point R x - p) * ‖point R (corner R p - x)‖⁻¹ := by
          simp only [F,g10]
          rw [max_eq_right (by linarith)]
        rw [g12,mul_div_right_comm,← mul_sub,abs_mul]
        gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum fun x _ => g5 x).trans_lt ?_)
    rw [← Finset.sum_mul]
    have g6 : ∑ x ∈ box (L * R), |well e (point R x - p) / (R:ℝ) ^ 3| ≤ max B 1 := by
      have g7 := (hB R hR (.well s L e p) (by simp)).1
      rw [Piece.well,Piece.atom,Atom.weight,sample_sum _ fun _ => abs_zero] at g7
      exact g7.trans (le_max_left _ _)
    have g7 : max B 1 * (η / (2 * (max B 1))) = η / 2 := by field_simp
    have g8 := mul_le_mul_of_nonneg_right g6 hη'.le
    linarith
  have h3 := h2.add h1
  rw [zero_add] at h3
  exact h3.congr fun R => by simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
