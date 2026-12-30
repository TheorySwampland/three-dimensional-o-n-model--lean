module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Domination.Graph

/-! The free information density is unchanged by rotating all the
spins. This lets us use the marginal comparison for a graph with
a common spin even though the external field fixes an axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment

open Finset MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Exterior (read)
open NonGaussian.Threshold (betaChi_pos)
open Equator.Prior.Volume (Config Weight haar mean blend continuous_blend bond)
open Turn (ensemble tilted integral_tilted)
open scoped InnerProductSpace

variable {Λ U : Finset Site} {F : Config → ℝ} {o : ↥Λ} {a : ↥Λ → ℝ}

def rotate (z : Circle) (σ : Config) : Config := fun i => rotateSpin (XY.spinMul z) (σ i)

theorem preserving (z : Circle) : MeasurePreserving (rotate z) haar haar := by
  have h := rotateSpin_measurePreserving (XY.spinMul z)
  have he := Measure.infinitePi_map_pi (fun _ : Site => sphereLaw 2)
    (f := fun _ => rotateSpin (XY.spinMul z)) fun _ => h.measurable
  rw [h.map_eq] at he
  exact ⟨Measurable.of_eval fun i => h.measurable.comp (measurable_pi_apply i),he⟩

theorem free_rotate (D : Finset Site) (z : Circle) (σ : Config) :
    (free D).f (rotate z σ) = (free D).f σ := by
  have he (e : Site × Fin 3) : bond (rotate z σ) e = bond σ e := by
    have hh (x : Circle) : z*x = x/z⁻¹ := by rw [div_eq_mul_inv,inv_inv,mul_comm]
    simp only [bond,rotate,XY.inner_eq,XY.point_rotate,hh,div_div_div_cancel_right]
  have hz (i : Site) : Cut.extend (0 : ↥D → ℝ) i = 0 := by simp [Cut.extend]
  rw [free,Cut.tilted_part,Cut.tilted_part,Cut.part,Cut.part]
  simp only [he,hz,zero_mul]

theorem free_dens (D S : Finset Site) (z : Circle) (σ : Config) :
    (free D).dens S (rotate z σ) = (free D).dens S σ := by
  have hi := integral_map (μ := haar) (preserving z).measurable.aemeasurable
    (f := fun τ => (free D).f (blend S (rotate z σ) τ))
    ((free D).continuous.comp ((continuous_blend S).comp
      (Continuous.prodMk_right (rotate z σ)))).aestronglyMeasurable
  rw [(preserving z).map_eq] at hi
  refine hi.trans (integral_congr_ae (.of_forall fun τ => ?_))
  have he : blend S (rotate z σ) (rotate z τ) = rotate z (blend S σ τ) := by
    funext i
    by_cases h : i ∈ S <;> simp [blend,rotate,h]
  dsimp only
  rw [he,free_rotate]

theorem gain_rotate (D J P T : Finset Site) (z : Circle) (σ : Config) :
    gain (free D) J P T (rotate z σ) = gain (free D) J P T σ := by
  simp only [gain,free_dens]

theorem rotate_integral (hi : Isolated o a) (ha : 0 ≤ a)
    (hU : U ⊆ Λ) (ho : o.val ∉ U) (hf : Continuous F) (hd : DependsOn F (U : Set Site))
    (hr : ∀ z σ, F (rotate z σ) = F σ) (σ : Config) :
    (∫ τ, F τ ∂(ensemble (tilted a)).toMeasure) =
      ∫ τ, F τ ∂(graphLaw (ghost betaChi_pos.le o ha) σ).toMeasure := by
  let G := fun η => F (fillRegion Λ σ η)
  have hg : Continuous G := hf.comp (continuous_fill _ _)
  have he : (fun τ => G (read Λ τ)) = F := funext fun τ =>
    hd fun i h => dite_eq_left (hU h)
  have hh (η : Pattern 2 Λ) : G (relativeSpin o η) = G η := by
    let z := (XY.point (η o))⁻¹
    refine Eq.trans ?_ (hr z (fillRegion Λ σ η))
    refine hd fun i h => XY.point.injective ?_
    let j : ↥Λ := ⟨i,hU h⟩
    have hn : j ≠ o := fun he => ho ((show i = o.val from congrArg Subtype.val he) ▸ h)
    simp only [fillRegion,dite_eq_left (hU h),rotate,XY.point_rotate]
    rw [relativeSpin_point o η hn]
    exact div_eq_inv_mul _ _
  have h := integral_tilted a hg.measurable
  rw [he,← ghost_mean hi ha] at h
  rw [h,graphLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill _ _).measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment
end
