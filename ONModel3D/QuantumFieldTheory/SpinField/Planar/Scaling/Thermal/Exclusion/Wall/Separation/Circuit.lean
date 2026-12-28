module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Sheet

/-! A finite continuous decision of finite continuous decisions
is another decision. A uniform loss modulus holds on the unit cube,
including when the outer decision has no inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter

variable {I A : Type*} {r : ℕ}

def circuit (F : Decision I) (G : Fin F.count → Decision A) : Decision A :=
  let α := Σ k : Fin F.count, Fin (G k).count
  let e := Fintype.equivFin α
  ⟨Fintype.card α,fun a => (G (e.symm a).1).label (e.symm a).2,
    ⟨fun z => F.score (fun k => (G k).score (fun j => z (e ⟨k,j⟩))),
      F.score.continuous.comp (continuous_pi fun k => (G k).score.continuous.comp
        (continuous_pi fun _ => continuous_apply _))⟩,
    fun _ => F.range _⟩

theorem read_circuit (F : Decision I) (G : Fin F.count → Decision A) (z : A → ℝ) :
    (circuit F G).read z = F.score (fun k => (G k).read z) := by
  let α := Σ k : Fin F.count, Fin (G k).count
  let e := Fintype.equivFin α
  let u : α → A := fun a => (G a.1).label a.2
  change F.score (fun k => (G k).score (fun j => z (u (e.symm (e ⟨k,j⟩))))) = _
  simp only [Equiv.symm_apply_apply]
  rfl

private theorem modulus (F : Decision I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x ∈ Set.Icc (0 : Fin F.count → ℝ) 1,
      ∀ y ∈ Set.Icc (0 : Fin F.count → ℝ) 1,
        |F.score x - F.score y| ≤ ε + (∑ k, |x k - y k|)/δ := by
  obtain ⟨δ,hd,he⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0:Fin F.count → ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      F.score.continuous.continuousOn) _ hε
  refine ⟨δ,hd,fun x hx y hy => ?_⟩
  by_cases hu : ∀ k, dist (x k) (y k) < δ
  · have hv := he x hx y hy ((dist_pi_lt_iff hd).mpr hu)
    rw [Real.dist_eq] at hv
    exact hv.le.trans (le_add_of_nonneg_right (by positivity))
  push Not at hu
  obtain ⟨k,hk⟩ := hu
  rw [Real.dist_eq] at hk
  have hf := F.range x
  have hg := F.range y
  have hb : |F.score x - F.score y| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith only [hf.1,hf.2,hg.1,hg.2])
  refine hb.trans ((one_le_div hd).mpr ?_ |>.trans (le_add_of_nonneg_left hε.le))
  exact hk.trans (Finset.single_le_sum (f := fun i => |x i - y i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _))

theorem circuit_accuracy (F : Decision I) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ X Y : Fin F.count → Reading, (∀ k, Valid (X k)) → (∀ k, Valid (Y k)) →
      (∀ k, loss vacuum (X k) (Y k) < d) →
      loss vacuum (fun σ => F.score (fun k => X k σ)) (fun σ => F.score (fun k => Y k σ)) <
        ε := by
  obtain ⟨δ,hd,he⟩ := modulus F (half_pos hε)
  let n := (F.count:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let d := (ε/2 * δ)/(n+1)
  have hp : 0 < d := by unfold d; positivity
  refine ⟨d,hp,fun X Y hx hy hl => ?_⟩
  have hv (Z : Fin F.count → Reading) (hz : ∀ k, Valid (Z k)) :
      Valid (fun σ => F.score (fun k => Z k σ)) :=
    ⟨F.score.continuous.measurable.comp (Measurable.of_eval fun k => (hz k).1),
      fun _ => F.range _⟩
  have hi (k) (_ : k ∈ Finset.univ) := ((hx k).gap (hy k)).int vacuum
  have ht := (integrable_finsetSum Finset.univ hi).div_const δ
  have hc : Integrable (fun _ : Spin => ε/2) vacuum := integrable_const _
  refine lt_of_le_of_lt (integral_mono (((hv X hx).gap (hv Y hy)).int vacuum) (hc.add ht)
    (fun σ => he _ ⟨fun k => ((hx k).2 σ).1,fun k => ((hx k).2 σ).2⟩ _
      ⟨fun k => ((hy k).2 σ).1,fun k => ((hy k).2 σ).2⟩)) ?_
  rw [integral_add' hc ht,integral_const,probReal_univ,one_smul,integral_div,
    integral_finsetSum _ hi]
  refine (add_lt_add_right ?_ (ε/2)).trans_eq (add_halves ε)
  refine (div_lt_iff₀ hd).mpr ((Finset.sum_le_sum (fun k _ => (hl k).le)).trans_lt ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hw : (n+1)*d = ε/2 * δ := mul_div_cancel₀ _ (by positivity)
  change n*d < ε/2 * δ
  linarith only [hp,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
