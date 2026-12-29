module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Plan
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedMoment

/-! Joint estimates on the inserted plan and on the array restored
with its Palm intensity. Absolute values are summed before taking
the moment, so there is no dependence on the number of shifts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

local notation "Ω" => SpinConfiguration 2

variable (N : Nets) (W : Grid.Window) (d : Length.Band)
    {ω : Sample} {i : Nets.Label} {S : Finset Nets.Label} {r : ℕ}

variable {M : ℝ} {p : ℕ} {μ : Grid.Law}

def size (r : ℕ) (V : Site → Observable) : Observable :=
  fun σ => ∑ u ∈ box r, |V u σ|

theorem size_nonneg (r : ℕ) (V : Site → Observable) (σ : Ω) :
    0 ≤ size r V σ := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mass_moment (hc : N.Comparable) (hp : 1 ≤ p)
    (c : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (hμ : Input d r μ) (ω : Sample) :
    let f := size r (N.changes W (XY.freeState d) c b ω)
    MemLp f p μ.toMeasure ∧ lpNorm f p μ.toMeasure ≤ massPrice N W p * M ^ 27 := by
  let X := N.changes W (XY.freeState d) c b ω
  let Y := fun u σ => |X u σ|
  have h (u) := changes_estimate N W d hc hp c b hr hM ω u
  have hx (u) : MemLp (X u) p μ.toMeasure :=
    (h u).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hy (u) : MemLp (Y u) p μ.toMeasure := by
    simpa only [Y,Real.norm_eq_abs] using! (hx u).norm
  dsimp only
  rw [show size r (N.changes W (XY.freeState d) c b ω) = ∑ u ∈ box r, Y u by
    funext σ
    rw [Finset.sum_apply]
    rfl]
  refine ⟨memLp_finsetSum' _ (fun u _ => hy u),
    (lpNorm_sum_le (fun u _ => hy u) (by exact_mod_cast hp)).trans ?_⟩
  have hb (u) : lpNorm (Y u) p μ.toMeasure ≤ N.incidence ω b u *
      (2 * (price N W p * M ^ 24)) := by
    unfold Y
    rw [lpNorm_fun_abs (hx u).aestronglyMeasurable]
    exact (h u).moment μ hμ
  refine (Finset.sum_le_sum (fun u _ => hb u)).trans ?_
  rw [← Finset.sum_mul]
  have hh := price_pos N W p
  refine (mul_le_mul_of_nonneg_right (N.incidence_sum hc hM ω b (box r))
    (by positivity : 0 ≤ 2 * (price N W p * M ^ 24))).trans_eq ?_
  unfold massPrice
  ring

theorem mean_moment (hc : N.Comparable) (hp : 1 ≤ p)
    (c : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (hμ : Input d r μ) :
    let F := fun ω => size r (N.changes W (XY.freeState d) c b ω)
    let Z := Mesh.Root.mean (N.palmLaw b).toMeasure F
    MemLp Z p μ.toMeasure ∧ lpNorm Z p μ.toMeasure ≤ massPrice N W p * M ^ 27 := by
  intro F Z
  have he : Measurable (fun x : Sample × Ω => F x.1 x.2) :=
    Finset.measurable_fun_sum _ fun u _ => (N.measurable_changes W (XY.freeState d) c b u).abs
  have hq := massPrice_pos N W p
  have hm := (N.depth_one false).trans (hM false)
  obtain ⟨hi,hj⟩ := Grid.joint_moment (π := (N.palmLaw b).toMeasure) (F := F) hp
    (by positivity : 0 ≤ massPrice N W p * M ^ 27) he
    (mass_moment N W d hc hp c b hr hM hμ)
  obtain ⟨hL,hB⟩ := Response.Root.mean_le (μ := μ) (N.palmLaw b) (F := F) hp he hi
  exact ⟨hL,hB.trans hj⟩

theorem restored_le (hc : N.Comparable) (c : Part) (b : Bool) (r : ℕ) (σ : Ω) :
    size r (N.restored W (XY.freeState d) c b) σ ≤ N.intensity b *
      Mesh.Root.mean (N.palmLaw b).toMeasure
        (fun ω => size r (N.changes W (XY.freeState d) c b ω)) σ := by
  simp only [Nets.restored,restore,Mesh.Root.mean,Pi.smul_apply,smul_eq_mul,size]
  rw [integral_finsetSum _ (fun u _ => (section_integrable N W d hc c b u σ).abs),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [abs_mul,abs_of_pos (N.intensity_pos b)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (N.intensity_pos b).le

theorem difference_moment (hc : N.Comparable) (hp : 1 ≤ p)
    (c : Part) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (hμ : Input d r μ) :
    lpNorm (size r (N.difference W (XY.freeState d) c)) p μ.toMeasure ≤
      (N.intensity true + N.intensity false) * (massPrice N W p * M ^ 27) := by
  let F := fun b ω => size r (N.changes W (XY.freeState d) c b ω)
  let G := fun b => N.intensity b • Mesh.Root.mean (N.palmLaw b).toMeasure (F b)
  have hf (b) : MemLp (G b) p μ.toMeasure ∧
      lpNorm (G b) p μ.toMeasure ≤ N.intensity b * (massPrice N W p * M ^ 27) := by
    obtain ⟨hi,hb⟩ := mean_moment N W d hc hp c b hr hM hμ
    refine ⟨hi.const_smul _,?_⟩
    unfold G
    rw [lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
      Real.norm_eq_abs,abs_of_pos (N.intensity_pos b)]
    exact mul_le_mul_of_nonneg_left hb (N.intensity_pos b).le
  rw [add_mul]
  refine (lpNorm_mono_real ((hf true).1.add (hf false).1) ?_).trans
    ((lpNorm_add_le (hf true).1 (by exact_mod_cast hp)).trans
      (add_le_add (hf true).2 (hf false).2))
  intro σ
  rw [Real.norm_of_nonneg (size_nonneg _ _ _)]
  refine le_trans ?_ (add_le_add (restored_le N W d hc c true r σ)
    (restored_le N W d hc c false r σ))
  unfold size
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update
end
