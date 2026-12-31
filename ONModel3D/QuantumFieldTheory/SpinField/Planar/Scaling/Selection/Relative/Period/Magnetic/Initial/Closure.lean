module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Block

/-! Exterior readings are closed under finite linear combinations and
bounded limits on ordinary diagrams. Only convergence against the
local polynomial observables is required on the field side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Exterior

open MeasureTheory Filter Finset Network Network.Flow Critical Metric
open Slot (Local point)
open Packing (Points cube)
open Stress.Shear.Net.Law (memLp_product)
open Critical.Interaction (Kernel)
open scoped Topology Classical

variable {κ ι : Type} {F : Frame κ} {u q d : ℝ} {μ : FieldLaw 2}
    {g : Layout F u q} {η : Wide} {L : Table.Map (Local F u)} {Z : Field 2 → ℝ}

theorem of_pair (hm : FirstZero.RegularLaw μ) (hZ : MemLp Z 2 μ.toMeasure)
    (hp : ∀ (k : ℕ) (c : Fin k → Fin 2) (f : Fin 2 → RealTest),
      (∀ j, tsupport ⇑(f j) ⊆ closedBall 0 q) →
      (∫ x, g.reading η (fun j => ⇑(f j)) d L c x ∂Measure.pi (fun _ => cube)) =
        ∫ ω, (∏ i, ω (componentTest (c i) (f (c i)))) * Z ω ∂μ.toMeasure) :
    Exterior g η d μ L Z := by
  refine ⟨hm,hZ,?_,hp⟩
  have ht := hp 0 Fin.elim0 (fun _ => 0) (by simp)
  have he (x : Points 0) : g.diagram Fin.elim0 x =
      ⟨Placement.empty,Placement.valid_empty F u⟩ := by
    apply Subtype.ext
    rw [g.diagram_val _ (fun i => Fin.elim0 i)]
    exact congrArg (Sigma.mk 0) (Subsingleton.elim _ _)
  have hv (x : Points 0) : g.reading η (fun _ => ⇑(0 : RealTest)) d L Fin.elim0 x =
      N.eval _ (Report.vacuum F u η) L := by
    rw [Layout.reading,ite_eq_left (show Good q x from fun i => Fin.elim0 i),
      Fintype.prod_empty,one_mul,he]
    rfl
  simp only [hv,Fintype.prod_empty,one_mul,integral_const,probReal_univ,one_smul] at ht
  exact ht

theorem linear [Fintype ι] (hm : FirstZero.RegularLaw μ) (hw : Admissible F η d)
    {Y : ι → Table.Map (Local F u)} {W : ι → Field 2 → ℝ}
    (h : ∀ i, Exterior g η d μ (Y i) (W i)) (a : ι → ℝ)
    (he : ∀ k (c : Fin k → Fin 2) (x : Points k), Good q x →
      N.eval _ (point η (g.diagram c x)) L =
        ∑ i, a i * N.eval _ (point η (g.diagram c x)) (Y i)) :
    Exterior g η d μ L (fun ω => ∑ i, a i * W i ω) := by
  refine of_pair hm (memLp_finsetSum _ (fun i _ => (h i).moment.const_mul _)) ?_
  intro k c f hf
  let G := fun j => ⇑(f j)
  let B (ω : Field 2) := ∏ i, ω (componentTest (c i) (f (c i)))
  have hb : MemLp B 2 μ.toMeasure :=
    memLp_product hm.products (fun i => componentTest (c i) (f (c i)))
  calc
    _ = ∫ x, ∑ i, a i * g.reading η G d (Y i) c x ∂Measure.pi (fun _ => cube) := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : Good q x
      · simp only [Layout.reading,ite_eq_left hx,he k c x hx,mul_sum,G]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      simp [Layout.reading,hx]
    _ = ∫ ω, ∑ i, a i * (B ω * W i ω) ∂μ.toMeasure := by
      have hi (i : ι) : Integrable (fun ω => a i * (B ω * W i ω)) μ.toMeasure :=
        (hb.integrable_mul (h i).moment).const_mul _
      rw [integral_finsetSum _ (fun i _ =>
        (g.integrable_reading η hw (fun j => (f j).continuous) (Y i) c).const_mul _),
        integral_finsetSum _ (fun i _ => hi i)]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_const_mul,integral_const_mul]
      exact congrArg (a i * ·) ((h i).pair k c f hf)
    _ = _ := by
      refine integral_congr_ae (.of_forall fun ω => ?_)
      dsimp only
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem blocks [Fintype ι] (hm : FirstZero.RegularLaw μ) (hw : Admissible F η d)
    {K : Kernel 2} (hp : RepresentsCompactMoments μ K)
    {A : Stress.Multiple.Expansion.Window.Table ι} (ha : A.compact)
    {Y : ι → Table.Map (Local F u)}
    (h : ∀ i, Reads g η d (Y i) (smearing K (A.term i))) :
    Exterior g η d μ (∑ i, A.coeff i • Y i) A.value := by
  refine linear hm hw (fun i => (h i).block hm hp (ha i)) A.coeff ?_
  intro k c x _
  simp only [map_sum,map_smul,smul_eq_mul]

theorem limit (hm : FirstZero.RegularLaw μ) (hw : Admissible F η d)
    {Y : ℕ → Table.Map (Local F u)} {W : ℕ → Field 2 → ℝ}
    (h : ∀ n, Exterior g η d μ (Y n) (W n)) (hZ : MemLp Z 2 μ.toMeasure)
    {C : ℝ} (hb : ∀ n k (c : Fin k → Fin 2) (x : Points k), Good q x →
      ‖Y n (g.diagram c x)‖ ≤ C)
    (ht : ∀ k (c : Fin k → Fin 2) (x : Points k), Good q x →
      Tendsto (fun n => Y n (g.diagram c x)) atTop (𝓝 (L (g.diagram c x))))
    (hp : ∀ k (c : Fin k → Fin 2) (f : Fin 2 → RealTest),
      (∀ j, tsupport ⇑(f j) ⊆ closedBall 0 q) →
      Tendsto (fun n => ∫ ω, (∏ i, ω (componentTest (c i) (f (c i)))) * W n ω ∂μ.toMeasure)
        atTop (𝓝 (∫ ω, (∏ i, ω (componentTest (c i) (f (c i)))) * Z ω ∂μ.toMeasure))) :
    Exterior g η d μ L Z := by
  refine of_pair hm hZ ?_
  intro k c f hf
  have hr := g.reading_limit η (f := fun j => ⇑(f j)) hw (fun j => (f j).continuous)
    c (fun n => hb n k c) (ht k c)
  simp_rw [fun n => (h n).pair k c f hf] at hr
  exact tendsto_nhds_unique hr (hp k c f hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Exterior
end
