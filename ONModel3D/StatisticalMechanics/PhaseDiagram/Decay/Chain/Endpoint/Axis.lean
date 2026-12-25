module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Top
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Link

/-! The two-point function of the residues at a displacement along a coordinate axis is at most
that of the ordinary labels, endpoint.md, the upper bound of decay-vanish.md, 四.10. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε : ℝ} {p q : Space} {L L' R : ℕ}

/-- The two-point function of the residues does not see the size of the box. -/
theorem link_box (hR : 1 ≤ R) (hε : 0 < ε) (hp : ‖p‖ + 2 * ε < L) (hq : ‖q‖ + 2 * ε < L)
    (hp' : ‖p‖ + 2 * ε < L') (hq' : ‖q‖ + 2 * ε < L') : link i j ν L ε R p q = link i j ν L' ε R p q := by
  have h1 {p : Space} {L : ℕ} (hp : ‖p‖ + 2 * ε < L) : tsupport (fun x => well ε (x - p)) ⊆ Metric.ball 0 L :=
    fun x hx => by
      rw [mem_ball_zero_iff]
      linarith [(well_region hε p hx).2,norm_le_norm_sub_add x p]
  simp only [link,taken,read,List.map_append,List.map_cons,List.map_nil,Piece.well,Piece.atom,
    sample_box hR (h1 hp) (h1 hp'),sample_box hR (h1 hq) (h1 hq')]

/-- The value at the center of a small shell. -/
theorem center_value (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    {q₀ : Space} {a : Fin 3} (ha : IsImage a (0:Space) q₀) (hε : 0 < ε) (ht : 64 * ε ≤ |q₀ a|)
    (hL : ‖q₀‖ + |q₀ a| + 3 * ε < L) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, sway i j ν L ε R 0 q₀ ≤ 1 + η := by
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  obtain ⟨M,hM,hu⟩ := sway_uniform h hij hf hε L
  have hq0 : |q₀ a| ≤ ‖q₀‖ := Tensor.abs_apply_le q₀ a
  have ht0 : 0 < ‖q₀‖ := by linarith
  let ζ := A ^ 2 * η / (2 * ‖q₀‖)
  have hζ : 0 < ζ := by positivity
  obtain ⟨κ₀,hκ₀,h1⟩ := taken_continuous (hf.bounded h hij) h hε ha (by simpa using ht)
    (by rw [norm_zero]; linarith) (by linarith) hζ
  let κ := min (κ₀ / 2) (min (|q₀ a| / 16) (η * ‖q₀‖ / (32 * (M + 1))))
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by linarith) (by positivity))
  have hκ1 : 2 * κ ≤ κ₀ := by linarith [min_le_left (κ₀ / 2) (min (|q₀ a| / 16) (η * ‖q₀‖ / (32 * (M + 1))))]
  have hκ2 : κ ≤ |q₀ a| / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ η * ‖q₀‖ / (32 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨e,L',he,heε,hL',h2⟩ := top_average h hij hf hκ (by linarith) (by positivity : 0 < η / 4) hε (L:ℝ)
  have hsh := dust_shell q₀ hκ
  have geo {y : Space} (hy : κ ≤ ‖y - q₀‖ ∧ ‖y - q₀‖ ≤ 2 * κ) : 7 / 8 * ‖q₀‖ ≤ ‖y‖ ∧
      ‖y‖ ≤ ‖q₀‖ + |q₀ a| / 8 ∧ |‖q₀‖ - ‖y‖| ≤ 2 * κ := by
    have h3 := abs_norm_sub_norm_le q₀ y
    rw [norm_sub_rev] at h3
    have h4 := abs_le.mp (h3.trans hy.2)
    exact ⟨by linarith,by linarith,h3.trans hy.2⟩
  obtain ⟨M',hM',hu'⟩ := sway_uniform h hij hf he L
  -- change of the scale under the average
  have h3 : Tendsto (fun R => ∫ y, (sway i j ν L ε R 0 y - sway i j ν L e R 0 y) ∂dust q₀ κ) atTop
      (𝓝 0) := by
    refine expect_small (S := {y | κ ≤ ‖y - q₀‖ ∧ ‖y - q₀‖ ≤ 2 * κ}) (M := M + M') hsh (fun R =>
      (measurable_sway L ε R measurable_const measurable_id).sub
        (measurable_sway L e R measurable_const measurable_id)) ?_ fun y hy => ?_
    · filter_upwards [hu,hu'] with R g1 g2 y hy
      obtain ⟨k1,k2,-⟩ := geo hy
      have hw {e : ℝ} (he : 0 < e) (heε : e ≤ ε) : Wide L e [0,y] := by
        simp only [Wide,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
          List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true,zero_sub,
          norm_neg,norm_zero]
        refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith
      exact (abs_sub _ _).trans (add_le_add (g1 _ _ (hw hε le_rfl)) (g2 _ _ (hw he heε)))
    · obtain ⟨k1,k2,-⟩ := geo hy
      have h4 := link_change (hf.null h hij) (L := L) (p := 0) (q := y) he heε
        (by rw [zero_sub,norm_neg]; linarith) (by rw [norm_zero]; linarith) (by linarith)
      have h5 : ∀ᶠ R in atTop, |‖(0:Space) - y‖ / (4 * coefficient i j ν R ^ 2)| ≤
          ‖(0:Space) - y‖ / (4 * A ^ 2) := by
        filter_upwards [hp] with R hR
        have hα := hA.trans_le hR.1
        rw [abs_of_nonneg (by positivity)]
        gcongr
        exact hR.1
      have h6 := (tendsto_mul_zero h5 h4).neg
      rw [neg_zero] at h6
      refine h6.congr fun R => ?_
      rw [sway,sway]
      ring
  filter_upwards [h1,h2,h3.eventually_le_const (by positivity : 0 < η / 4),hu,hp,eventually_ge_atTop 1,
    hu'] with R g1 g2 g3 g4 g5 hR g8
  have hα := hA.trans_le g5.1
  set α := coefficient i j ν R
  have hw {e : ℝ} (he : 0 < e) (heε : e ≤ ε) {y : Space} (hy : κ ≤ ‖y - q₀‖ ∧ ‖y - q₀‖ ≤ 2 * κ) :
      Wide L e [0,y] := by
    obtain ⟨k1,k2,-⟩ := geo hy
    simp only [Wide,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true,zero_sub,
      norm_neg,norm_zero]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith
  have i1 : Integrable (fun y => sway i j ν L ε R 0 y) (dust q₀ κ) :=
    bounded_integrable (S := {y | κ ≤ ‖y - q₀‖ ∧ ‖y - q₀‖ ≤ 2 * κ})
      (measurable_sway L ε R measurable_const measurable_id) hsh fun y hy => g4 _ _ (hw hε le_rfl hy)
  have hbox : ∀ᵐ y ∂dust q₀ κ, sway i j ν L' e R 0 y = sway i j ν L e R 0 y := by
    filter_upwards [hsh] with y hy
    obtain ⟨k1,k2,-⟩ := geo hy
    rw [sway,sway,link_box hR he (L := L') (L' := L) (by rw [norm_zero]; linarith) (by linarith)
      (by rw [norm_zero]; linarith) (by linarith)]
  rw [integral_congr_ae hbox] at g2
  have i2 : Integrable (fun y => sway i j ν L e R 0 y) (dust q₀ κ) :=
    bounded_integrable (S := {y | κ ≤ ‖y - q₀‖ ∧ ‖y - q₀‖ ≤ 2 * κ})
      (measurable_sway L e R measurable_const measurable_id) hsh fun y hy => g8 _ _ (hw he heε hy)
  rw [integral_sub i1 i2] at g3
  have key : ∀ᵐ y ∂dust q₀ κ, sway i j ν L ε R 0 q₀ - η / 2 ≤ sway i j ν L ε R 0 y := by
    filter_upwards [hsh] with y hy
    obtain ⟨k1,k2,k3⟩ := geo hy
    have y0 : 0 < ‖y‖ := by linarith
    have g6 := (abs_le.mp (g1 y (hy.2.trans hκ1))).1
    change -ζ ≤ link i j ν L ε R 0 y - link i j ν L ε R 0 q₀ at g6
    have g7 := g4 _ _ (hw hε le_rfl hy)
    have e1 : sway i j ν L ε R 0 q₀ - sway i j ν L ε R 0 y =
        ‖q₀‖ / (4 * α ^ 2) * (link i j ν L ε R 0 q₀ - link i j ν L ε R 0 y) +
          (‖q₀‖ - ‖y‖) / ‖y‖ * sway i j ν L ε R 0 y := by
      rw [sway,sway,zero_sub,zero_sub,norm_neg,norm_neg]
      change ‖q₀‖ * _ / (4 * α ^ 2) - ‖y‖ * _ / (4 * α ^ 2) = _ + _ * (‖y‖ * _ / (4 * α ^ 2))
      field_simp
      ring
    have e2 : ‖q₀‖ / (4 * α ^ 2) * (link i j ν L ε R 0 q₀ - link i j ν L ε R 0 y) ≤ η / 8 := by
      calc _ ≤ ‖q₀‖ / (4 * α ^ 2) * ζ := by gcongr; linarith
        _ ≤ ‖q₀‖ / (4 * A ^ 2) * ζ := by gcongr; exact g5.1
        _ = _ := by simp only [ζ]; field_simp; norm_num
    have e3 : (‖q₀‖ - ‖y‖) / ‖y‖ * sway i j ν L ε R 0 y ≤ η / 8 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_div,abs_norm]
      calc _ ≤ 2 * κ / (7 / 8 * ‖q₀‖) * M := by gcongr
        _ ≤ 2 * (η * ‖q₀‖ / (32 * (M + 1))) / (7 / 8 * ‖q₀‖) * (M + 1) := by gcongr; linarith
        _ = η / 14 := by field_simp; norm_num
        _ ≤ _ := by linarith
    linarith
  have h7 := integral_mono_ae (integrable_const _) i1 key
  rw [integral_const,probReal_univ,one_smul] at h7
  linarith

/-- The upper bound for axial displacements. -/
theorem rigid_axis (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    RigidAxis i j ν := by
  intro p a t r ε L hε hr ht hL η hη
  have ht0 : 0 < t := by linarith
  let q₀ : Space := EuclideanSpace.single a t
  have hq0 : ‖q₀‖ = t := by rw [PiLp.norm_single,Real.norm_of_nonneg ht0.le]
  have hqa : q₀ a = t := by simp [q₀]
  have him : IsImage a (0:Space) q₀ := fun l hl => by simp [q₀,hl]
  let e := min ε (t / 64)
  have he : 0 < e := by positivity
  have heε : e ≤ ε := min_le_left _ _
  have het : 64 * e ≤ t := by linarith [min_le_right ε (t / 64)]
  obtain ⟨L',hL'⟩ := exists_nat_gt (2 * ‖p‖ + 2 * t + 4 * ε)
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  have hB : 0 < B := by
    obtain ⟨R,h3,h4⟩ := hp.exists
    linarith
  have np := norm_nonneg p
  have hpq : ‖p - (p + q₀)‖ = t := by rw [sub_add_cancel_left,norm_neg,hq0]
  have hq1 : ‖p + q₀‖ ≤ ‖p‖ + t := (norm_add_le _ _).trans_eq (by rw [hq0])
  have h1 := center_value h hij hf (L := L') him he (by rw [hqa,abs_of_pos ht0]; exact het)
    (by rw [hq0,hqa,abs_of_pos ht0]; linarith) (by positivity : 0 < η * t / (16 * B ^ 2))
  have h2 := link_change (hf.null h hij) (L := L') he heε (by rw [hpq]; linarith) (by linarith)
    (by linarith : ‖p + q₀‖ + 3 * ε < L')
  obtain ⟨κ,hκ,h3⟩ := taken_continuous (hf.bounded h hij) h he him (L := L')
    (by rw [hqa]; simpa [abs_of_pos ht0] using het) (by rw [norm_zero]; linarith)
    (by rw [hq0]; linarith) (by positivity : 0 < η / 8)
  have h4 := center_move (hf.bounded h hij) he (p := 0) (q := q₀) (L := L')
    (by rw [zero_sub,norm_neg,hq0]; linarith) (by rw [norm_zero]; linarith) (by rw [hq0]; linarith)
    (by positivity : 0 < η / 8)
  filter_upwards [h1,h2.abs.eventually_le_const (by rw [abs_zero]; positivity : |(0:ℝ)| < η / 8),h3,h4,
    half_small he,(tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually_le_const hκ,hp]
    with R g1 g2 g3 g4 g5 g6 g7
  have hα := hA.trans_le g7.1
  have hR := g5.1
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have nn := node_near hR p
  have nb : ‖node R p‖ ≤ ‖p‖ + 2 / R := node_norm hR p
  have e0 : p + q₀ - node R p = q₀ + (p - node R p) := by abel
  have hs1 : ‖p - node R p‖ + 2 * e < L' := by linarith [g5.2]
  have hs2 : ‖p + q₀ - node R p‖ + 2 * e < L' := by
    rw [e0]
    linarith [g5.2,norm_add_le q₀ (p - node R p)]
  have k1 : link i j ν L ε R p (p + q₀) = link i j ν L' ε R p (p + q₀) :=
    link_box hR hε (by linarith) (by linarith) (by linarith) (by linarith)
  have k2 := link_translate (i := i) (j := j) (L := L') h.stationary hR he (-corner R p) (p := p)
    (q := p + q₀) (by linarith) (by rw [point_neg,← sub_eq_add_neg]; exact hs1) (by linarith)
    (by rw [point_neg,← sub_eq_add_neg]; exact hs2)
  simp only [point_neg,← sub_eq_add_neg] at k2
  have k3 := g4 (p - node R p) (p + q₀ - node R p) (corner_node hR p) (by
    rw [e0,add_sub_cancel_left]
    exact nn)
  have k4 := g3 (p + q₀ - node R p) (by
    rw [e0,add_sub_cancel_left]
    exact nn.trans g6)
  change |link i j ν L' e R 0 (p + q₀ - node R p) - link i j ν L' e R 0 q₀| ≤ η / 8 at k4
  change link i j ν L' e R (p - node R p) (p + q₀ - node R p) = _ at k2
  rw [k2] at k3
  have k5 : link i j ν L' e R 0 q₀ ≤ 4 * coefficient i j ν R ^ 2 * t⁻¹ + η / 4 := by
    rw [sway,zero_sub,norm_neg,hq0,div_le_iff₀ (by positivity)] at g1
    have k6 : link i j ν L' e R 0 q₀ ≤ (1 + η * t / (16 * B ^ 2)) * (4 * coefficient i j ν R ^ 2) / t := by
      rw [le_div_iff₀ ht0,mul_comm]
      exact g1
    refine k6.trans ?_
    have k7 : coefficient i j ν R ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hα.le g7.2 2
    calc _ = 4 * coefficient i j ν R ^ 2 * t⁻¹ + η / (4 * B ^ 2) * coefficient i j ν R ^ 2 := by
          field_simp
          ring
      _ ≤ 4 * coefficient i j ν R ^ 2 * t⁻¹ + η / (4 * B ^ 2) * B ^ 2 := by gcongr
      _ = _ := by field_simp
  change link i j ν L ε R p (p + q₀) ≤ _
  rw [k1]
  have a1 := abs_le.mp g2
  have a2 := abs_le.mp k3
  have a3 := abs_le.mp k4
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
