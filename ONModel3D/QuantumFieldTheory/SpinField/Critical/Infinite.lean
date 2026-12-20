module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Distribution
import NonzeroQFT.OSJointSampling

/-! Remove the spatial cutoff at a fixed spacing. Absolute summability
allows arbitrary bijections of the lattice which preserve the spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (summable_norm_joint_latticePoint)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

theorem norm_spinMoment_le (ν : ProbabilityMeasure (SpinConfiguration N))
    (l : Fin n → Fin N) (z : Fin n → Site) : ‖spinMoment ν l z‖ ≤ 1 := by
  have h (σ : SpinConfiguration N) : ‖∏ i, (σ (z i)).val (l i)‖ ≤ 1 := by
    rw [norm_prod]
    have hi (i : Fin n) : ‖(σ (z i)).val (l i)‖ ≤ 1 :=
      (PiLp.norm_apply_le _ _).trans_eq (by simp)
    simpa using (Finset.prod_le_prod₀ (fun i _ => norm_nonneg ((σ (z i)).val (l i)))
      (fun i _ => hi i) (s := Finset.univ))
  simpa [spinMoment] using norm_integral_le_of_norm_le_const
    (μ := ν.toMeasure) (f := fun σ => ∏ i, (σ (z i)).val (l i)) (Eventually.of_forall h)

def jointTerm (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (l : Fin n → Fin N) (f : Test 2 n) (z : Fin n → Site) : ℂ :=
  (jointWeight ν a l z : ℂ) * f (jointPoint a z)

theorem summable_jointTerm (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (l : Fin n → Fin N) (f : Test 2 n) : Summable (jointTerm ν a l f) := by
  refine Summable.of_norm_bounded
    ((summable_norm_joint_latticePoint a.property n f).mul_left
      ‖amplitude ν (meshRadius a) ^ n‖) fun z => ?_
  rw [jointTerm, norm_mul, Complex.norm_real, jointWeight, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (norm_spinMoment_le ν l z)) (norm_nonneg _)

def tupleEmbedding (n : ℕ) (S : Finset Site) : (Fin n → ↥S) ↪ (Fin n → Site) where
  toFun z i := (z i).val
  inj' _ _ he := funext fun i => Subtype.ext (congrFun he i)

theorem tupleBox_tendsto (n : ℕ) :
    Tendsto (fun r => Finset.univ.map (tupleEmbedding n (box r))) atTop atTop := by
  refine tendsto_atTop.mpr fun S => ?_
  have he : ∀ᶠ r in atTop, ∀ z ∈ S, ∀ i, z i ∈ box r := by
    apply (eventually_all_finset S).mpr
    intro z _
    apply eventually_all.mpr
    intro i
    filter_upwards [box_tendsto.eventually (eventually_ge_atTop {z i})] with r hr
    exact hr (Finset.mem_singleton_self _)
  filter_upwards [he] with r hr z hz
  exact Finset.mem_map.mpr ⟨fun i => ⟨z i,hr z hz i⟩,Finset.mem_univ _,rfl⟩

theorem tendsto_jointSum_tsum (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (l : Fin n → Fin N) (f : Test 2 n) :
    Tendsto (fun r => jointSum ν a (box r) l f) atTop (𝓝 (∑' z, jointTerm ν a l f z)) := by
  have h := (summable_jointTerm ν a l f).hasSum.comp (tupleBox_tendsto n)
  refine h.congr fun r => ?_
  simp only [Function.comp_apply, Finset.sum_map]
  rfl

/-- The coefficient at a tuple depends only on its orbit under symmetries
of the law. Repetitions and the component word are kept unchanged. -/
theorem jointWeight_reindex (a : Spacing) (l : Fin n → Fin N) (e : Site → Site)
    (he : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ e) ν.toMeasure ν.toMeasure)
    (z : Fin n → Site) : jointWeight ν a l (e ∘ z) = jointWeight ν a l z := by
  have hi := integral_map he.aemeasurable (continuous_spinProduct l z).aestronglyMeasurable
  rw [he.map_eq] at hi
  exact congrArg (amplitude ν (meshRadius a) ^ n * ·) hi.symm

theorem tsum_jointTerm_reindex (a : Spacing) (l : Fin n → Fin N) (e : Site ≃ Site)
    (he : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ e) ν.toMeasure ν.toMeasure)
    (f g : Test 2 n) (h : ∀ z, g (jointPoint a z) = f (jointPoint a (e ∘ z))) :
    (∑' z, jointTerm ν a l g z) = ∑' z, jointTerm ν a l f z := by
  let E := Equiv.piCongrRight (fun _ : Fin n => e)
  rw [← E.tsum_eq (jointTerm ν a l f)]
  apply tsum_congr
  intro z
  change (jointWeight ν a l z : ℂ) * g (jointPoint a z) =
    (jointWeight ν a l (e ∘ z) : ℂ) * f (jointPoint a (e ∘ z))
  rw [jointWeight_reindex a l e he, h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
