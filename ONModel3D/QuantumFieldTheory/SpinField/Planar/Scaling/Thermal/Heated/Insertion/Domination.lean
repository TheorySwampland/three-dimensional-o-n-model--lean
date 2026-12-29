module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Table
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Interior
import ONModel3D.StatisticalMechanics.FiniteDLR

/-! Lower the coupling on a finite set of bonds of a free volume. Inside
the retained boxes the coupling is homogeneous and equal to the lowered
one, so the pinning costs at the lowered coupling still bound the
marginal on the boxes. The compact table is the limit of such volumes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge StatisticalMechanics.LayerBridge.Twist
open NonGaussian (betaChi)
open Stress Stress.Fixed Stress.Fixed.Construction.WallGate
open scoped Topology

variable {K : Type} [Fintype K] {Ω V : Finset Site} {D S T : K → Finset Site}
    {A : Finset LatticeBond} {γ b d : ℝ}

/-- The coupling of the volume after the bonds in A are lowered by d. -/
def lowered (γ d : ℝ) (A : Finset LatticeBond) (Ω : Finset Site) :
    ↥(incidentBonds Ω) → ℝ :=
  XY.decrease (XY.freeCoupling γ Ω Ω) (XY.cut A (fun _ => d) Ω) 1

private theorem lowered_weight (o : ↥Ω) (hA : ∀ e ∈ A, e.1 ∈ Ω ∧ target e ∈ Ω)
    (z : ↥Ω → Circle) :
    graphWeight (first o) (last o) (lowered γ d A Ω) z =
      sample Ω (bondTilt 2 A fun _ => d) z * induced γ o Ω z := by
  have hs : A ⊆ incidentBonds Ω := fun e he => mem_incident.mpr (.inl (hA e he).1)
  have hp (x : Site) (hx : x ∈ Ω) :
      XY.point (fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm z) x) = z ⟨x,hx⟩ := by
    rw [fillRegion,dite_eq_left hx]
    exact XY.point.apply_symm_apply _
  rw [sample,bondTilt_apply,← XY.sum_cut_mul hs (fun _ => d)
    (fun e => bondValue 2 e (fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm z))),
    induced,graphWeight,graphWeight,← Real.exp_add,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e.val ∈ A
  · obtain ⟨hx,hy⟩ := hA _ he
    rw [bondValue_apply,XY.inner_eq,hp _ hx,hp _ hy]
    simp only [lowered,XY.decrease,first,last,index,dite_eq_left hx,dite_eq_left hy]
    ring
  simp only [lowered,XY.decrease,XY.cut,ite_eq_right he]
  ring

private theorem lowered_average (o : ↥Ω) (hA : ∀ e ∈ A, e.1 ∈ Ω ∧ target e ∈ Ω)
    {F : Observable} (hF : Continuous F) (hd : DependsOn F (Ω : Set Site)) :
    Twist.average (graphWeight (first o) (last o) (lowered γ d A Ω)) (sample Ω F) =
      (∫ σ, F σ * bondTilt 2 A (fun _ => d) σ ∂(volumeLaw γ Ω 0 (exterior 0)).toMeasure) /
        ∫ σ, bondTilt 2 A (fun _ => d) σ ∂(volumeLaw γ Ω 0 (exterior 0)).toMeasure := by
  let B := bondTilt 2 A (fun _ => d)
  have hb : DependsOn B (Ω : Set Site) := by
    intro σ τ h
    simp only [B,bondTilt_apply,bondValue_apply]
    refine congrArg (fun x => Real.exp (-x)) (Finset.sum_congr rfl fun e he => ?_)
    rw [h _ (hA e he).1,h _ (hA e he).2]
  have hz : 0 < ∫ z, induced γ o Ω z ∂XY.product ↥Ω :=
    total_pos (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _)
  have h₁ := average_induced γ o (Finset.Subset.refl Ω) (hF.mul B.continuous)
    (fun _ _ h => congrArg₂ (· * ·) (hd h) (hb h))
  have h₂ := average_induced γ o (Finset.Subset.refl Ω) B.continuous hb
  change _ = (∫ σ, (F * ⇑B) σ ∂(volumeLaw γ Ω 0 (exterior 0)).toMeasure) /
    ∫ σ, B σ ∂(volumeLaw γ Ω 0 (exterior 0)).toMeasure
  rw [← h₁,← h₂,Twist.average,Twist.average,Twist.average,div_div_div_cancel_right₀ hz.ne']
  simp only [lowered_weight o hA]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact (mul_assoc _ _ _).symm

private theorem lowered_separates (H : Family Ω D S T) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (o : ↥Ω) (hA : ∀ e ∈ A, e.1 ∈ Ω ∧ target e ∈ Ω)
    (hD : ∀ k, incidentBonds (D k \ T k) ⊆ A) :
    Separates (first o) (last o) (lowered (b+d) d A Ω) (retained b Ω D)
      (region Ω (unionOf S)) (region Ω (unionOf D \ unionOf T)) (region Ω (unionOf T)) := by
  have h := H.separates hb o
  refine ⟨h.observed,h.disjoint,h.nonneg,fun e => ?_,h.inside,fun e he => ?_⟩
  · refine (H.retained_le hb e).trans ?_
    simp only [lowered,XY.decrease,XY.cut,XY.freeCoupling]
    by_cases hi : e.val.1 ∈ Ω ∧ target e.val ∈ Ω
    · simp only [ite_eq_left hi]
      split <;> linarith only [hd]
    have ha : e.val ∉ A := fun ha => hi (hA _ ha)
    simp only [ite_eq_right hi,ite_eq_right ha,mul_zero,sub_zero,le_refl]
  rw [H.retained_incident hb o e he]
  simp only [lowered,XY.decrease,XY.cut,XY.freeCoupling]
  by_cases hi : e.val.1 ∈ Ω ∧ target e.val ∈ Ω
  · simp only [first,last,index,mem_region,dite_eq_left hi.1,dite_eq_left hi.2] at he
    have hx : ∃ k, e.val ∈ incidentBonds (D k \ T k) := by
      rcases he with he | he <;>
      · obtain ⟨hu,ht⟩ := Finset.mem_sdiff.mp he
        obtain ⟨i,hi'⟩ := mem_unionOf.mp hu
        have hm := Finset.mem_sdiff.mpr ⟨hi',fun h₀ => ht (mem_unionOf.mpr ⟨i,h₀⟩)⟩
        exact ⟨i,mem_incident.mpr (by first | exact .inl hm | exact .inr hm)⟩
    obtain ⟨k,hk⟩ := hx
    have ha : e.val ∈ A := hD k hk
    simp only [ite_eq_left hi,ite_eq_left ha]
    ring
  have ha : e.val ∉ A := fun ha => hi (hA _ ha)
  simp only [ite_eq_right hi,ite_eq_right ha,mul_zero,sub_zero]

theorem lowered_estimate (H : Family Ω D S T) (hb : 0 ≤ b) (hd : 0 ≤ d) (o : ↥Ω)
    (hA : ∀ e ∈ A, e.1 ∈ Ω ∧ target e ∈ Ω) (hD : ∀ k, incidentBonds (D k \ T k) ⊆ A)
    {C : K → ℝ} (hC : ∀ k, 0 < C k) (hc : ∀ k, Cost b (D k) (S k) (T k) (C k))
    {F : K → Observable} (hf : ∀ k, Continuous (F k)) (hp : ∀ k σ, 0 ≤ F k σ)
    (hs : ∀ k, DependsOn (F k) (S k : Set Site)) :
    (∫ σ, (∏ k, F k σ) * bondTilt 2 A (fun _ => d) σ
        ∂(volumeLaw (b+d) Ω 0 (exterior 0)).toMeasure) /
      (∫ σ, bondTilt 2 A (fun _ => d) σ ∂(volumeLaw (b+d) Ω 0 (exterior 0)).toMeasure) ≤
      (∏ k, C k) * ∏ k, ∫ σ, F k σ ∂(volumeLaw b (D k) 0 (exterior 0)).toMeasure := by
  have hs' (k : K) : DependsOn (F k) (D k : Set Site) :=
    (hs k).mono (Finset.coe_subset.mpr (H.observed k))
  have hs₀ : DependsOn (fun σ => ∏ k, F k σ) (Ω : Set Site) :=
    fun _ _ hu => Finset.prod_congr rfl fun k _ => hs' k fun x hx => hu x (H.contains k hx)
  have he := product_upper
    (lowered_separates H hb hd o hA hD)
    (D := fun k => region Ω (D k)) (W := fun k => induced b o (D k))
    (F := fun k => sample Ω (F k))
    (fun _ _ hij => region_disjoint (H.separated hij))
    (fun _ => continuous_graphWeight _ _ _) (fun _ => graphWeight_pos _ _ _)
    (fun k => induced_depends b o (H.contains k)) (retained_weight b o D) hC
    (fun k => by rw [H.region_observation,H.region_boundary]; exact
      (hc k).pinBound o (H.contains k))
    (fun k => continuous_sample (hf k)) (fun k _ => hp k _)
    (fun k => by
      rw [H.region_observation]
      exact sample_depends ((H.observed k).trans (H.contains k)) (hs k))
  rw [← lowered_average o hA (continuous_finsetProd Finset.univ fun k _ => hf k) hs₀]
  exact he.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun k _ =>
    average_induced b o (H.contains k) (hf k) (hs' k)))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T' : ℕ → ℝ} {M R : ℕ} {t : ℝ}

/-- The marginals of the compact table on separated boxes inside the
heated region, at the pinning costs of the heated coupling. -/
theorem table_estimate (hν : IsFreeBoundaryState betaChi ν)
    (hb : 0 ≤ temperature betaChi T' R t) (hd : 0 ≤ t / T' R)
    (H : ∀ᶠ m in atTop, Family (box m) D S T) (hD : ∀ k, D k \ T k ⊆ box (M*R))
    {C : K → ℝ} (hC : ∀ k, 0 < C k)
    (hc : ∀ k, Cost (temperature betaChi T' R t) (D k) (S k) (T k) (C k))
    {F : K → Observable} (hf : ∀ k, IsBoundedObservable (F k))
    (hs : ∀ k, DependsOn (F k) (S k : Set Site)) :
    (∫ σ, ∏ k, |F k σ| ∂(Dose.table ν T' M R t).toMeasure) ≤ (∏ k, C k) * ∏ k,
      ∫ σ, |F k σ| ∂(volumeLaw (temperature betaChi T' R t) (D k) 0 (exterior 0)).toMeasure := by
  refine bounded_comparison _ _ (fun k => (S k : Set Site)) (fun X hX hp hl => ?_) F hf hs
  let A := incidentBonds (box (M*R))
  let B := bondTilt 2 A (fun _ => t / T' R)
  let G : C(SpinConfiguration 2,ℝ) :=
    ⟨fun σ => ∏ k, X k σ,continuous_finsetProd Finset.univ fun k _ => hX k⟩
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hB : 0 < ∫ σ, B σ ∂ν.toMeasure :=
    OrderedPhase.Longitudinal.integral_weight_pos _ B.continuous (fun _ => Real.exp_pos _)
  have hl' := (((ProbabilityMeasure.continuous_integral_continuousMap (G*B)).tendsto _).comp ht).div
    (((ProbabilityMeasure.continuous_integral_continuousMap B).tendsto _).comp ht) hB.ne'
  have he := Dose.table_eq ν T' M R t G
  dsimp only at he
  change (∫ σ, G σ ∂(Dose.table ν T' M R t).toMeasure) ≤ _
  rw [he]
  refine le_of_tendsto hl' ?_
  filter_upwards [H,eventually_subset_box (A.image Prod.fst ∪ A.image target)] with m hm hm'
  have hβ : temperature betaChi T' R t + t / T' R = betaChi := sub_add_cancel _ _
  have h := lowered_estimate hm hb hd ⟨0,origin_mem m⟩ (A := A)
    (fun e he => ⟨hm' (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
      hm' (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩)
    (fun k e he => mem_incident.mpr ((mem_incident.mp he).imp (fun h => hD k h) (fun h => hD k h)))
    hC hc hX hp hl
  rw [hβ] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
