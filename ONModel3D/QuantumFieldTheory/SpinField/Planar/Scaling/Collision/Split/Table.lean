module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sum
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-!
# Finite tables of magnetic windows

Sampling includes the field unit and the cell volume at every insertion.
The table identity holds for signed compact tests as well as nonnegative
ones, and the same lattice window is used for both choices of charge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open Critical MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {S : LatticeFamily} {f g : RealTest}

/-- A compactly supported test has a finitely supported sample at any
positive spacing. The zero extension outside this domain allows mapping
a list of tests without carrying support witnesses in the list. -/
def weight (z : UnitFn) (a : Spacing) (f : RealTest) : Duration.Window := by
  classical
  exact if h : HasCompactSupport ⇑f then
    (a.val ^ 3 * (z a).val) • OrderedPhase.compactSample (inverseMesh a) f h
  else 0

theorem weight_apply (z : UnitFn) (a : Spacing) (hf : HasCompactSupport ⇑f) (x : Site) :
    weight z a f x = a.val ^ 3 * (z a).val * f (latticePoint a.val x) := by
  rw [weight, dite_eq_left hf, Finsupp.smul_apply, smul_eq_mul, OrderedPhase.compactSample_apply,
    samplePoint_inverseMesh]
  rfl

theorem weight_nonneg (z : UnitFn) (a : Spacing) (hf : Window f) : 0 ≤ weight z a f := by
  intro x
  rw [Finsupp.zero_apply, weight_apply z a hf.1]
  exact mul_nonneg (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le) (hf.2 _)

theorem weight_mono (z : UnitFn) (a : Spacing) (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) (h : ∀ x, f x ≤ g x) : weight z a f ≤ weight z a g := by
  intro x
  rw [weight_apply z a hf, weight_apply z a hg]
  exact mul_le_mul_of_nonneg_left (h _) (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le)

/-- A pointwise comparison of linear combinations gives a comparison
of the finite tables before any limit is taken. -/
theorem weight_sum_le (z : UnitFn) (a : Spacing) {ι : Type} [Fintype ι]
    (c : ι → ℝ) (f : ι → RealTest) (F : RealTest) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hF : HasCompactSupport ⇑F) (h : ∀ x, ∑ i, c i * f i x ≤ F x) :
    ∑ i, c i • weight z a (f i) ≤ weight z a F := by
  intro x
  rw [Finsupp.finsetSum_apply, weight_apply z a hF]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h _)
    (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finsupp.smul_apply, smul_eq_mul, weight_apply z a (hf i), mul_left_comm]

theorem magnetic_weight (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (hf : HasCompactSupport ⇑f) (σ : SpinConfiguration 2) :
    magnetic ((z a).val • S a σ) f = Duration.window 0 1 (weight z a f) σ := by
  have he (s : Spin 2) : Charge.coord 0 1 s = (XY.point s : ℂ) := by
    rw [Charge.coord, mul_comm Complex.I]
    rfl
  have hs : HasSum (fun x : Site => (weight z a f x : ℂ) * Charge.coord 0 1 (σ x))
      (magnetic ((z a).val • S a σ) f) := by
    simpa only [weight_apply z a hf, he] using hasSum_magnetic hS z a σ f
  unfold Duration.window Finsupp.sum
  exact hs.unique (hasSum_sum_of_ne_finset_zero fun x hx => by
    rw [Finsupp.notMem_support_iff.mp hx, Complex.ofReal_zero, zero_mul])

/-- Signed products, including repeated or coincident labels, are read
in the same finite table with no extra normalization. -/
theorem table (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    {p n : List RealTest} (hp : ∀ f ∈ p, HasCompactSupport ⇑f)
    (hn : ∀ f ∈ n, HasCompactSupport ⇑f) :
    (moment (law ν S z a) p n).re =
      Duration.windowed 0 1 ν (↑(p.map (weight z a))) (↑(n.map (weight z a))) := by
  rw [← Removal.sample_value ν hS z a p n, Removal.value, Duration.windowed]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards with σ
  simp only [Duration.spread, Multiset.map_coe, Multiset.prod_coe, map_list_prod,
    List.map_map, Function.comp_def]
  refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun u hu => ?_))
    (congrArg List.prod (List.map_congr_left fun u hu => ?_))
  · exact magnetic_weight hS z a (hp u hu) σ
  · exact congrArg (starRingEnd ℂ) (magnetic_weight hS z a (hn u hu) σ)

theorem table_repeated (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (k : ℕ) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    repeated (law ν S z a) k f g =
      Duration.windowed 0 1 ν (Multiset.replicate k (weight z a f))
        (Multiset.replicate k (weight z a g)) := by
  simpa only [repeated, List.map_replicate, Multiset.coe_replicate] using
    table ν hS z a (p := List.replicate k f) (n := List.replicate k g)
      (fun _ hu => (List.mem_replicate.mp hu).2.symm ▸ hf)
      (fun _ hu => (List.mem_replicate.mp hu).2.symm ▸ hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
end
