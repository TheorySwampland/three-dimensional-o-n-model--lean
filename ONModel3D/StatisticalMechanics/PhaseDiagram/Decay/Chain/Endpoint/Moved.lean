module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Shifted

/-! The average of the three-point word with the middle scale in the middle is the one with the
middle point at the origin and the other two marks independent, up to the ratio of the scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ ε : ℝ} {L n : ℕ} {k l m : Fin n}

/-- The three moves for a bounded function of two points. -/
theorem three_moves {K M : ℝ} (h2 : ∀ (c d : Space) (s M : ℝ) (F : Space → ℝ),
      0 < s → Measurable F → (∀ y, |F y| ≤ M) →
        |∫ y, F (y + d) ∂dust c s - ∫ y, F y ∂dust c s| ≤ K * M * (‖d‖ / s)) (hK : 0 ≤ K)
    (h : Steps q₀ b κ δ) (hkm : m < k) (hml : l < m) {G : Space × Space → ℝ} (hG : Measurable G)
    (hM : ∀ w, |G w| ≤ M) {R : ℕ} (hR : 1 ≤ R) :
    |∫ q, G (q k - node R (q m),q l - node R (q m)) ∂stair q₀ κ δ n -
      ∫ q, G (q m,q l) ∂stair q₀ κ δ n| ≤
        2 * (K * M) * δ + K * M * (2 / R / rung κ δ l) + K * M * (2 / R / rung κ δ k) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0,0))
  have hrl := h.rung_pos l
  have hrm := h.rung_pos m
  have hrk := h.rung_pos k
  have hm0 : (m : ℕ) ≠ 0 := by
    have : (l : ℕ) < m := hml
    omega
  have hk0 : (k : ℕ) ≠ 0 := by
    have : (m : ℕ) < k := hkm
    omega
  have hkl : l < k := hml.trans hkm
  have hν := measurable_node R
  -- the largest mark
  have s1 := move_first (P := (shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ m))
    (c := if (l : ℕ) = 0 then q₀ else 0) (s := rung κ δ l) (ρ := 2 * rung κ δ m + 2 / R) (M := M)
    h2 hK hrl (f := fun w : Space × Space × Space => G (w.2.1 - node R w.2.2,w.1))
    (hG.comp (by fun_prop)) (fun w => hM _) (d := fun w => -node R w.2) (by fun_prop) (by
      have h3 : ∀ᵐ w ∂(shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ m), ‖w.2‖ ≤ 2 * rung κ δ m :=
        Measure.quasiMeasurePreserving_snd.ae (shell_high h hm0)
      filter_upwards [h3] with w hw
      rw [norm_neg]
      linarith [node_norm hR w.2])
  -- the smallest mark
  have s2 := move_first (P := (shellLaw q₀ κ δ m).prod (shellLaw q₀ κ δ l))
    (c := if (k : ℕ) = 0 then q₀ else 0) (s := rung κ δ k) (ρ := 2 / R) (M := M)
    h2 hK hrk (f := fun w : Space × Space × Space => G (w.1 - w.2.1,w.2.2))
    (hG.comp (by fun_prop)) (fun w => hM _) (d := fun w => w.1 - node R w.1) (by fun_prop)
    (.of_forall fun w => node_near hR w.1)
  -- the middle mark
  have s3 := move_first (P := (shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l))
    (c := if (m : ℕ) = 0 then q₀ else 0) (s := rung κ δ m) (ρ := 2 * rung κ δ k) (M := M)
    h2 hK hrm (f := fun w : Space × Space × Space => G (-w.1,w.2.2))
    (hG.comp (by fun_prop)) (fun w => hM _) (d := fun w => -w.1) (by fun_prop) (by
      have h3 : ∀ᵐ w ∂(shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l), ‖w.1‖ ≤ 2 * rung κ δ k :=
        Measure.quasiMeasurePreserving_fst.ae (shell_high h hk0)
      filter_upwards [h3] with w hw
      rwa [norm_neg])
  have e1 := expect_triple (q₀ := q₀) (κ := κ) (δ := δ) hkl.ne hml.ne hkm.ne'
    (f := fun w => G (w.2.1 - node R w.2.2,w.1 + -node R w.2.2)) (hG.comp (by fun_prop))
  have e2 := expect_triple (q₀ := q₀) (κ := κ) (δ := δ) hkl.ne hml.ne hkm.ne'
    (f := fun w => G (w.2.1 - node R w.2.2,w.1)) (hG.comp (by fun_prop))
  have e3 := expect_triple (q₀ := q₀) (κ := κ) (δ := δ) hkm.ne' hkl.ne' hml.ne'
    (f := fun w => G (w.1 + (w.2.1 - node R w.2.1) - w.2.1,w.2.2)) (hG.comp (by fun_prop))
  have e4 := expect_triple (q₀ := q₀) (κ := κ) (δ := δ) hkm.ne' hkl.ne' hml.ne'
    (f := fun w => G (w.1 - w.2.1,w.2.2)) (hG.comp (by fun_prop))
  have e5 := expect_triple (q₀ := q₀) (κ := κ) (δ := δ) hkm.ne hml.ne' hkl.ne'
    (f := fun w => G (-(w.1 + -w.2.1),w.2.2)) (hG.comp (by fun_prop))
  have e6 := expect_triple (q₀ := q₀) (κ := κ) (δ := δ) hkm.ne hml.ne' hkl.ne'
    (f := fun w => G (-w.1,w.2.2)) (hG.comp (by fun_prop))
  unfold shellLaw at s1 s2 s3 e1 e2 e3 e4 e5 e6
  rw [← e1,← e2] at s1
  rw [← e3,← e4] at s2
  rw [← e5,← e6] at s3
  have f1 : ∫ q, G (-q m,q l) ∂stair q₀ κ δ n = ∫ q, G (q m,q l) ∂stair q₀ κ δ n := by
    rw [expect_pair (f := fun w => G (-w.1,w.2)) hml.ne' (hG.comp (by fun_prop)),
      expect_pair (f := fun w => G (w.1,w.2)) hml.ne' (hG.comp (by fun_prop)),
      integral_prod_symm (fun w : Space × Space => G (-w.1,w.2)) (.of_bound
        (hG.comp (by fun_prop)).aestronglyMeasurable M (.of_forall fun w => hM _)),
      integral_prod_symm (fun w : Space × Space => G (w.1,w.2)) (.of_bound
        (hG.comp (by fun_prop)).aestronglyMeasurable M (.of_forall fun w => hM _))]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [shellLaw,hm0,ite_false]
    exact dust_neg hrm.ne' fun x => G (x,y)
  have g1 (q : Fin n → Space) : q k + (q m - node R (q m)) - q m = q k - node R (q m) := by abel
  have g2 (q : Fin n → Space) : -(q m + -q k) = q k - q m := by abel
  simp only [g1] at s2
  simp only [g2] at s3
  simp only [← sub_eq_add_neg] at s1
  rw [f1] at s3
  have r1 : 2 * rung κ δ m / rung κ δ l ≤ δ := (div_le_iff₀ hrl).mpr (h.rung_le hml)
  have r2 : 2 * rung κ δ k / rung κ δ m ≤ δ := (div_le_iff₀ hrm).mpr (h.rung_le hkm)
  have hKM : 0 ≤ K * M := mul_nonneg hK hM0
  have t1 : K * M * ((2 * rung κ δ m + 2 / R) / rung κ δ l) ≤
      K * M * δ + K * M * (2 / R / rung κ δ l) := by
    rw [add_div,mul_add]
    gcongr
  have t2 : K * M * (2 * rung κ δ k / rung κ δ m) ≤ K * M * δ := by gcongr
  have a1 := abs_le.mp (s1.trans t1)
  have a2 := abs_le.mp s2
  have a3 := abs_le.mp (s3.trans t2)
  rw [abs_le]
  constructor <;> linarith

/-- The average of the three-point word. -/
theorem sweep_expect (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q₀ b : Space) (κ δ ε : ℝ) (L n : ℕ), Staged q₀ b κ δ ε L n →
      ∀ k m l : Fin n, m < k → l < m → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
        |∫ q, sweep i j ν L ε R (q m) (q k) (q l) ∂stair q₀ κ δ n -
          ∫ q, sweep i j ν L ε R 0 (q m) (q l) ∂stair q₀ κ δ n| ≤ C * δ + η := by
  obtain ⟨C,hC,h1⟩ := posed_fork h hij hf
  obtain ⟨K,hK,h2⟩ := dust_shift
  refine ⟨2 * (K * C),by positivity,fun q₀ b κ δ ε L n hS k m l hkm hml η hη => ?_⟩
  have hgood := hS.steps.good n
  obtain ⟨M,hM,hu⟩ := sweep_uniform h hij hf hS.pos L
  have hkl : l < k := hml.trans hkm
  let A (R : ℕ) (p : Space × Space) : ℝ := clip C (sweep i j ν L ε R 0 p.1 p.2)
  have hA (R : ℕ) : Measurable (A R) :=
    (measurable_clip C).comp (measurable_sweep L ε R measurable_const measurable_fst measurable_snd)
  have hA1 (R : ℕ) (p : Space × Space) : |A R p| ≤ C := clip_abs hC.le _
  have mk (k : Fin n) : Measurable fun q : Fin n → Space => q k := measurable_pi_apply k
  have hν := measurable_node
  have m1 (R : ℕ) : Measurable fun q : Fin n → Space =>
      A R (q k - node R (q m),q l - node R (q m)) := (hA R).comp (((mk k).sub ((hν R).comp (mk m))).prodMk
        ((mk l).sub ((hν R).comp (mk m))))
  have m2 (R : ℕ) : Measurable fun q : Fin n → Space => A R (q m,q l) :=
    (hA R).comp ((mk m).prodMk (mk l))
  have n1 := three_nodup hkm.ne hml.ne' hkl.ne'
  have n2 := origin_two_nodup hml.ne'
  have s1 : Tendsto (fun R => ∫ q, (sweep i j ν L ε R (q m) (q k) (q l) -
      A R (q k - node R (q m),q l - node R (q m))) ∂stair q₀ κ δ n) atTop (𝓝 0) := by
    refine expect_small (S := {q | Stepped q₀ b κ δ q}) (M := M + C) hgood (fun R =>
      (measurable_sweep L ε R (mk m) (mk k) (mk l)).sub (m1 R)) ?_ fun q hq => ?_
    · filter_upwards [hu] with R hR q hq
      exact (abs_sub _ _).trans (add_le_add (hR _ _ _ (hS.wide hq n1)) (hA1 R _))
    · have hF := hS.posed hq n1
      exact clip_limit (sweep_node h hij hf hS.pos hF) (h1 _ _ _ ε L hS.pos hF)
  have s3 : Tendsto (fun R => ∫ q, (sweep i j ν L ε R 0 (q m) (q l) - A R (q m,q l)) ∂stair q₀ κ δ n)
      atTop (𝓝 0) := by
    refine expect_small (S := {q | Stepped q₀ b κ δ q}) (M := M + C) hgood (fun R =>
      (measurable_sweep L ε R measurable_const (mk m) (mk l)).sub (m2 R)) ?_ fun q hq => ?_
    · filter_upwards [hu] with R hR q hq
      exact (abs_sub _ _).trans (add_le_add (hR _ _ _ (hS.wide hq n2)) (hA1 R _))
    · exact clip_limit (by simp) (h1 _ _ _ ε L hS.pos (hS.posed hq n2))
  filter_upwards [s1.abs.eventually_le_const (by rw [abs_zero]; exact (by positivity : 0 < η / 4)),
    s3.abs.eventually_le_const (by rw [abs_zero]; exact (by positivity : 0 < η / 4)),hu,
    eventually_shift (K * C) (rung κ δ l) (by positivity : 0 < η / 4),
    eventually_shift (K * C) (rung κ δ k) (by positivity : 0 < η / 4)] with R e1 e3 e4 e5 e6
  have i1 : Integrable (fun q => sweep i j ν L ε R (q m) (q k) (q l)) (stair q₀ κ δ n) :=
    bounded_integrable (S := {q | Stepped q₀ b κ δ q}) (measurable_sweep L ε R (mk m) (mk k) (mk l))
      hgood fun q hq => e4 _ _ _ (hS.wide hq n1)
  have i2 : Integrable (fun q => sweep i j ν L ε R 0 (q m) (q l)) (stair q₀ κ δ n) :=
    bounded_integrable (S := {q | Stepped q₀ b κ δ q})
      (measurable_sweep L ε R measurable_const (mk m) (mk l)) hgood fun q hq => e4 _ _ _ (hS.wide hq n2)
  have i3 : Integrable (fun q : Fin n → Space => A R (q k - node R (q m),q l - node R (q m)))
      (stair q₀ κ δ n) := .of_bound (m1 R).aestronglyMeasurable C (.of_forall fun q => hA1 R _)
  have i4 : Integrable (fun q : Fin n → Space => A R (q m,q l)) (stair q₀ κ δ n) :=
    .of_bound (m2 R).aestronglyMeasurable C (.of_forall fun q => hA1 R _)
  rw [integral_sub i1 i3] at e1
  rw [integral_sub i2 i4] at e3
  have s2 := three_moves h2 hK.le hS.steps hkm hml (hA R) (hA1 R) e5.1
  have a1 := abs_le.mp e1
  have a2 := abs_le.mp s2
  have a3 := abs_le.mp e3
  rw [abs_le]
  constructor <;> linarith [e5.2,e6.2]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
