module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sensor
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Lattice

/-! Expand a single slot of an actual magnetic word into individual
spin sites. The same coefficients are used for transport, Jacobian
and contact. Other slots may overlap and need no support condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source

open Critical Collision ConformalFieldTheory MeasureTheory
open FirstZero.Ball (RealWord)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped InnerProductSpace

variable {S : LatticeFamily} (ν : State) (z : Spacing → Spacing) (a : Spacing)
    (w : Word)

def marked (S : LatticeFamily) (i : Fin w.n) (x : Site) (σ : SpinConfiguration 2) : ℝ :=
  (∏ j ∈ Finset.univ.erase i,
    (z a).val * S a σ (componentTest (w.label j) (w.test j))) *
    (a.val ^ 3 * (z a).val * (σ x).val (w.label i))

def weight (S : LatticeFamily) (i : Fin w.n) (x : Site) : ℝ :=
  ∫ σ, marked z a w S i x σ ∂ν.toMeasure

theorem continuous_marked (hS : IsRawField S) (i : Fin w.n) (x : Site) :
    Continuous (marked z a w S i x) := by
  have hv : Continuous fun σ : SpinConfiguration 2 => (σ x).val :=
    continuous_subtypeVal.comp (continuous_apply x)
  have hs := (EuclideanSpace.proj (𝕜 := ℝ) (w.label i)).continuous.comp hv
  exact (continuous_finsetProd _ fun j _ =>
    continuous_const.mul ((continuous_eval_const _).comp (hS.continuous a))).mul
    (continuous_const.mul hs)

theorem read (hS : IsRawField S) {B : Finset Site} {g : RealTest} (l : Fin 2)
    (hg : ∀ x ∉ B, g (latticePoint a.val x) = 0) (σ : SpinConfiguration 2) :
    ((z a).val • S a σ) (componentTest l g) =
      ∑ x ∈ B, a.val ^ 3 * (z a).val * (σ x).val l * g (latticePoint a.val x) := by
  have h := ((lattice_scaled hS z a).2 σ (componentTest l g)).tsum_eq
  refine h.symm.trans ?_
  have he (x : Site) : (a.val ^ 3 * (z a).val) *
      ⟪componentTest (N := 2) l g (latticePoint a.val x), (σ x).val⟫_ℝ =
      a.val ^ 3 * (z a).val * (σ x).val l * g (latticePoint a.val x) := by
    rw [inner_componentTest (N := 2) l g]
    ring
  refine (tsum_congr he).trans (tsum_eq_sum fun x hx => ?_)
  rw [hg x hx, mul_zero]

theorem replace (hS : IsRawField S) {B : Finset Site} {g : RealTest} (i : Fin w.n)
    (hg : ∀ x ∉ B, g (latticePoint a.val x) = 0) :
    RealWord (law ν S z a) w.label (Function.update w.test i g) =
      ∑ x ∈ B, weight ν z a w S i x * g (latticePoint a.val x) := by
  unfold RealWord law
  rw [(lattice_scaled hS z).mixedMoment_map]
  have hi (x : Site) : Integrable
      (fun σ => marked z a w S i x σ * g (latticePoint a.val x)) ν.toMeasure :=
    ((continuous_marked z a w hS i x).mul
      (continuous_const (y := g (latticePoint a.val x)))).integrable_of_hasCompactSupport
      (μ := ν.toMeasure) (.of_compactSpace _)
  simp only [weight, ← integral_mul_const]
  rw [← integral_finsetSum _ (fun x _ => hi x)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [Lattice.product_replace]
  erw [read z a hS (w.label i) hg σ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    simp only [marked, smul_apply, smul_eq_mul, mul_assoc]

theorem insert (hS : IsRawField S) {B : Finset Site} {g : Fin w.n → RealTest}
    (hg : ∀ i x, x ∉ B → g i (latticePoint a.val x) = 0) :
    Lattice.insert (law ν S z a) w.label w.test g =
      ∑ x ∈ B, ∑ i, weight ν z a w S i x * g i (latticePoint a.val x) := by
  rw [Lattice.insert, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => replace ν z a w hS i (hg i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source
end
