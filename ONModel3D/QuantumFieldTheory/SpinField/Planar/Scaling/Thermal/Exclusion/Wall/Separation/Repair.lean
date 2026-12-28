module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Approximation

/-! If each magnetic face score can still be read magnetically
after conditioning on the inner ring, this remains true when a
distant angular report selects the score. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : Sheet h l j t I} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}
  {H J K : ι → Set Site}
  {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {q : ι → Spin → α} {F : α → Decision I}

def Sheet.Predicts (g : Sheet h l j t I) (J : ι → Set Site) : Prop :=
  ∀ F : Decision I, MagneticFactor h l j g (fun i => predictOld (J i) (g.score F i))

private theorem selected_loss (hS : IsRawField S) {i : ι} (r : Layer (D i) (L i) (B i)
    (H i) (J i) (K i)) (hq : ∀ k, Measurable (q k)) (hb : DependsOn (q i) (B i))
    {G : α → Decision I} (hf : ∀ a, DependsOn (g.score (F a) i) (L i))
    (hg : ∀ a, DependsOn (g.score (G a) i) (L i)) :
    loss (replaced (B i) (K i)) (average (H i) (J i) (switched h j g q F i))
      (switched h j g q G i) ≤
      ∑ a, loss vacuum (predictOld (J i) (g.score (F a) i)) (g.score (G a) i) := by
  let Z := fun a => average (H i) (J i) (g.score (F a) i)
  have hv (a) : Valid (fun σ => |Z a σ - g.score (G a) i σ|) :=
    (average_valid _ _ (g.valid hS _ _)).gap (g.valid hS _ _)
  have hi (a) (_ : a ∈ Finset.univ) :
      Integrable (fun σ => |Z a σ - g.score (G a) i σ|) (replaced (B i) (K i)) :=
    (hv a).int _
  have he (a) := r.inner_loss (g.valid hS (F a) i) (g.valid hS (G a) i) (hf a) (hg a)
  simp_rw [← he]
  unfold loss
  rw [← integral_finsetSum _ hi]
  have hy := average_valid (H i) (J i) (switched_valid (j := j) (g := g) (F := F) h hS hq i)
  have ht := switched_valid (j := j) (g := g) (F := G) h hS hq i
  refine integral_mono ((hy.gap ht).int _) (integrable_finsetSum _ hi) fun σ => ?_
  have ha : average (H i) (J i) (switched h j g q F i) σ = Z (q i σ) σ := by
    refine integral_congr_ae (.of_forall fun τ => ?_)
    have hr : q i (paste (H i) (σ,τ)) = q i σ :=
      hb (fun _ hu => StatisticalMechanics.keep_mem _ _ (r.retain hu))
    simp only [switched,hr]
  change |average (H i) (J i) (switched h j g q F i) σ - g.score (G (q i σ)) i σ| ≤ _
  rw [ha]
  exact Finset.single_le_sum (f := fun a => |Z a σ - g.score (G a) i σ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

theorem Piecewise.average_approx (hm : Piecewise h l j g B m)
    (hS : IsRawField S) (hl : g.On L) (hp : g.Predicts J)
    (hr : ∀ᶠ i in l, Layer (D i) (L i) (B i) (H i) (J i) (K i)) :
    Approximable h l j g B (fun i => replaced (B i) (K i))
      (fun i => average (H i) (J i) (m i)) := by
  cases hm with
  | @mk α _ _ _ q F hq hb =>
    intro ε hε
    let c := (Fintype.card α:ℝ)
    have hc : 0 ≤ c := by unfold c; positivity
    let δ := ε / (c+1)
    have hd : 0 < δ := div_pos hε (by positivity)
    choose G he using fun a => hp (F a) _ hd
    refine ⟨_,Piecewise.mk q G hq hb,?_⟩
    filter_upwards [hr,hb,eventually_all.mpr he,eventually_all.mpr fun a => hl.decision (F a),
      eventually_all.mpr fun a => hl.decision (G a)] with i hi hi' hh hf hg
    refine (selected_loss hS hi hq hi' hf hg).trans_lt
      ((Finset.sum_le_sum (fun a _ => (hh a).le)).trans_lt ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have ht : (c+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
    change c*δ < ε
    linarith only [hd,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
