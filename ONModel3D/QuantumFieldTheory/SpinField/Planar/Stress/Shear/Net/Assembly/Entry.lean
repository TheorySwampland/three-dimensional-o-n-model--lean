module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Pair
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Contraction

/-! The marked-plan average of the physical strain. The cell product
remains at its original two positions under the translation of a root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

namespace Passage

open Scaling Fixed Fixed.Construction Fixed.Construction.Mesh
open QFTInfra.WightmanAxiom (JointDistribution)
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open Response (mesh velocity)
open Response.Cell (product)
open Response.Smoothing (pair_zero pair_continuous read read_moment read_continuous)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ c : ℝ} {m : ℕ → ℕ}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {B C M A : ℝ} {X Y : Observable} {u : Response.Test}

open Law.Limit (discrete ordinary spacing reciprocal Pairing)
open Law.Sensor (table intensity measurement)
open Response.Root (entry weights)
variable {ℓ : ℝ} {a b : Spacing} {v : Site}

theorem product_continuous (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (u : Response.Test) : Continuous (product z b u) := by
  rw [show product z b u = _ from
    (pair_zero z b u.left u.right u.compact_left u.compact_right).symm]
  exact pair_continuous hS _ _ u.compact_left u.compact_right _

theorem product_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : HasFieldLimit atBot (law ν S z) μ) (u : Response.Test) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      Real.sqrt (∫ σ, product z (mesh n) u σ ^ 2 ∂ν.toMeasure) ≤ B := by
  obtain ⟨a,ha,hl⟩ := read_moment hν hS h 4 u.left u.compact_left
  obtain ⟨b,hb,hr⟩ := read_moment hν hS h 4 u.right u.compact_right
  refine ⟨Real.sqrt (Real.sqrt a * Real.sqrt b),by positivity,?_⟩
  filter_upwards [hl,hr] with n hn hn'
  let F := read z (mesh n) u.left u.compact_left 0
  let G := read z (mesh n) u.right u.compact_right 0
  have hf : Continuous F := read_continuous hS _ _ u.left u.compact_left 0
  have hg : Continuous G := read_continuous hS _ _ u.right u.compact_right 0
  have hi : Integrable (fun σ => (F σ ^ 2) ^ 2) ν.toMeasure :=
    ((hf.pow 2).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => (G σ ^ 2) ^ 2) ν.toMeasure :=
    ((hg.pow 2).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : product z (mesh n) u = fun σ => F σ * G σ :=
    (pair_zero z (mesh n) u.left u.right u.compact_left u.compact_right).symm
  have hd := abs_integral_mul_le_sqrt (f := fun σ => F σ ^ 2)
    (g := fun σ => G σ ^ 2) hi hj
  simp only [← pow_mul, show 2 * 2 = 4 from rfl] at hd
  simp only [he, mul_pow]
  refine Real.sqrt_le_sqrt ((le_abs_self _).trans (hd.trans ?_))
  exact mul_le_mul (Real.sqrt_le_sqrt (hn 0 (by norm_num)).1)
    (Real.sqrt_le_sqrt (hn' 0 (by norm_num)).1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem translated (hν : IsFreeBoundaryState betaChi ν) (v : Site)
    (hX : MemLp X 2 ν.toMeasure) (hY : Continuous Y)
    (hB : lpNorm X 2 ν.toMeasure ≤ B)
    (hC : Real.sqrt (∫ σ, Y σ ^ 2 ∂ν.toMeasure) ≤ C) :
    ‖∫ σ, X (shiftSpin v σ) * Y σ ∂ν.toMeasure‖ ≤ B * C := by
  have hp := (Threshold.reflected hν).1.stationary v
  have hi := hX.integrable_sq.aestronglyMeasurable
  rw [← hp.map_eq] at hi
  have he := integral_map hp.measurable.aemeasurable hi
  rw [hp.map_eq] at he
  have hb : Real.sqrt (∫ σ, X σ ^ 2 ∂ν.toMeasure) ≤ B := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hX.aestronglyMeasurable] at hB
    rw [Real.sqrt_eq_rpow]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, one_div]
      using! hB
  rw [Real.norm_eq_abs]
  have hi' := (hX.comp_measurePreserving hp).integrable_sq
  have hj := (hY.pow 2).integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  exact (abs_integral_mul_le_sqrt (f := X ∘ shiftSpin v) (g := Y) hi' hj).trans
    (mul_le_mul ((congrArg Real.sqrt he.symm).trans_le hb) hC
      (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hb))

def field (u : Response.Test) := strain (velocity u.stream)

theorem field_continuous (u : Response.Test) : Continuous (field u) := by
  have h := strain_isWindow (Response.velocity_compact u.compact_stream)
  exact continuous_matrix fun i j => (h.2.2 i j).continuous

def record (ν : Grid.Law) (z : Spacing → Spacing)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (ℓ M : ℝ)
    (u : Response.Test) (b : Spacing) (v : Site) (t : Grid.Net.Public H) : ℝ :=
  discrete ν z b v M (field u (position b v)) (Grid.Net.table W ν H k ℓ M t) u

def price (W : Grid.Window) (k : ℕ) (M C : ℝ) : ℝ :=
  let r := Grid.Net.variancePrice W k
  let a := Signal.rate r
  let B := max 2 r
  2 * (180 * C / 4096 * Grid.cost a B M (Grid.Net.Index k M) (Grid.powerPrice a B 2))

theorem record_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (hC : 0 < C) (hf : ∀ x i j, |field u x i j| ≤ C)
    (hb : Real.sqrt (∫ σ, product z b u σ ^ 2 ∂ν.toMeasure) ≤ B)
    (v : Site) (t : Grid.Net.Public H) :
    ‖record ν z W H k ℓ M u b v t‖ ≤ price W k M C * B := by
  have ht := Grid.Net.regular_table W H hν hk hℓ M t
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hw := Response.Root.bounded_affine ht.center hM hC.le (hf (position b v))
  have hr := Response.Root.centered_lp ht (Signal.rate_pos _) hB hM
    (by positivity : 0 ≤ 180 * C) hw (p := 2) (by norm_num) (Or.inl rfl)
  exact translated hν v hr.1 (product_continuous hS z b u) hr.2 hb

theorem record_integral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (u : Response.Test) (z : Spacing → Spacing) (b : Spacing) (v : Site) :
    Integrable (record ν z W H k ℓ M u b v) (Grid.Net.law H).toMeasure ∧
    (∫ σ, contraction (field u (position b v))
      (Grid.Net.reading W ν H k ℓ M (shiftSpin v σ)) * product z b u σ ∂ν.toMeasure) =
    (k:ℝ)^3 * ℓ⁻¹^3 * ∫ t, record ν z W H k ℓ M u b v t ∂(Grid.Net.law H).toMeasure := by
  let P := Grid.Net.plan W ν H k ℓ M
  let T := field u (position b v)
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hj := Response.Root.weights_joint (Grid.Net.valid_plan W H hν hk hℓ hM)
    (Signal.rate_pos _) hB hM T
  obtain ⟨hi,he⟩ := hj.condition hν v (product_continuous hS z b u)
  refine ⟨hi,?_⟩
  have hq (σ : SpinConfiguration 2) :
      contraction (field u (position b v)) (Grid.Net.reading W ν H k ℓ M σ) =
        Response.Root.raw ν ℓ M ((k:ℝ)^3) P.law P.data (weights P T) σ :=
    Response.Root.contraction_net hν W H hk hℓ hM
      (strain_symm (velocity u.stream) (position b v)) (Response.velocity_trace u.stream _) σ
  simp only [hq, Response.Root.raw, mul_assoc, integral_const_mul]
  exact congrArg ((k:ℝ)^3 * ·) (congrArg (ℓ⁻¹^3 * ·) he.symm)

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
