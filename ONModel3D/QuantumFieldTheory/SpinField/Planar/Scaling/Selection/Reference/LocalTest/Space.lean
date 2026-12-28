module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Combine

/-! All polynomial spatial weights on the stationary letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

/-- Square-integrable tests on the stationary letter law recovered
by finite projections, with summable layers at every polynomial weight. -/
def rapid (hk : K.push q = q) : Submodule ℝ (Hilbert q) where
  carrier := { f |
    Tendsto (fun n => (source hk).localize (cubes.box n) f) atTop (𝓝 f) ∧
    ∀ m, Memℓp (fun j => Spatial.component hk (stageWeight m) j f) 1 }
  zero_mem' := by
    simp only [Set.mem_ofPred_eq,map_zero]
    exact ⟨tendsto_const_nhds,fun _ => zero_mem_ℓp'⟩
  add_mem' := by
    rintro f g ⟨hf,af⟩ ⟨hg,ag⟩
    simp only [Set.mem_ofPred_eq,map_add]
    exact ⟨hf.add hg,fun m => (af m).add (ag m)⟩
  smul_mem' := by
    rintro c f ⟨hf,af⟩
    simp only [Set.mem_ofPred_eq,map_smul]
    exact ⟨hf.const_smul c,fun m => (af m).const_smul c⟩

theorem core_le (e : Estimates hk) : core hk ≤ rapid hk :=
  fun _ hf => ⟨converge hk hf,fun m => (e.spatial m).mem hf⟩

theorem of_summable {f : Hilbert q}
    (hf : Tendsto (fun n => (source hk).localize (cubes.box n) f) atTop (𝓝 f))
    (hs : ∀ m, Summable ((source hk).amount cubes (stageWeight m) f)) : f ∈ rapid hk := by
  refine ⟨hf,fun m => memℓp_gen ?_⟩
  simp only [ENNReal.toReal_one,Real.rpow_one]
  refine (hs m).congr fun j => ?_
  rw [Spatial.component,_root_.smul_apply,norm_smul_of_nonneg (zero_le_one.trans (weight_one m j))]
  rfl

def pack (hk : K.push q = q) (m : ℕ) : rapid hk →ₗ[ℝ] lp (fun _ : ℕ => Hilbert q) 1 where
  toFun f := ⟨fun j => Spatial.component hk (stageWeight m) j f.val,f.property.2 m⟩
  map_add' := by
    intro f g
    exact lp.ext (funext fun j => map_add (Spatial.component hk (stageWeight m) j) _ _)
  map_smul' := by
    intro c f
    exact lp.ext (funext fun j => map_smul (Spatial.component hk (stageWeight m) j) c _)

theorem sum (m : ℕ) (f : rapid hk) :
    HasSum ((source hk).amount cubes (stageWeight m) f.val) ‖pack hk m f‖ := by
  have he := lp.hasSum_norm (by norm_num) (pack hk m f)
  simp only [ENNReal.toReal_one,Real.rpow_one] at he
  refine he.congr_fun fun j => ?_
  change stageWeight m j * ‖(source hk).slice cubes j f.val‖ = ‖stageWeight m j • (source hk).slice cubes j f.val‖
  rw [norm_smul_of_nonneg (zero_le_one.trans (weight_one _ _))]

theorem lower (m : ℕ) (f : rapid hk) : ‖f.val‖ ≤ ‖pack hk m f‖ := by
  refine le_of_tendsto f.property.1.norm (Eventually.of_forall fun n => ?_)
  rw [← Sample.sum_slice]
  refine (norm_sum_le _ _).trans (le_trans ?_ (((sum m f).summable.sum_le_tsum (range (n+1))
    (fun j _ => mul_nonneg (zero_le_one.trans (weight_one m j)) (norm_nonneg _))).trans_eq
      (sum m f).tsum_eq))
  exact sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _) (weight_one m j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
