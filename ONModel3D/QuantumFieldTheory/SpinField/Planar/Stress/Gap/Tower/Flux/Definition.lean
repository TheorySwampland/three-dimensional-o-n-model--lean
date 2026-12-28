module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Collection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann

/-! # Lattice flux by exact integration over the cells of a unit shell -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Visitor (unitShell compact_unitShell)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {V : ι → PointSource n}
    {i : ι} {τ : Fin 3 × Fin 3 → ι} {A : Point 2 → Tensor} {k : ℕ}
    {t p : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {H : PointSource.Collection ι} {m : ℕ}


/-- The wall used for a single product of the central and displaced sources. -/
def inner (t : ℝ) (N : ℕ) : ℕ := ⌊t / 128 * N⌋₊

def outer (n : ℕ → ℕ) (t : ℝ) (j : ℕ) : ℕ := 16 * ⌊t * n j⌋₊

def nodes (t : ℝ) (N : ℕ) : Finset Site :=
  (box (4 * ⌊t * N⌋₊)).filter fun x => 20 * (inner t N : ℝ) < ‖x‖

def location (t : ℝ) (N : ℕ) (u : Point 2) : Site :=
  Stencil.site (mesh N) (t • u)

/-- The tensor coefficient is integrated before evaluation of the lattice word.
This counts each cell exactly, including cells cut by either boundary. -/
def weight (A : Point 2 → Tensor) (t : ℝ) (N : ℕ) (a b : Fin 3) (x : Site) : ℝ :=
  ∫ u in unitShell, if location t N u = x then A u a b / 2 else 0

def atom (V : ι → PointSource n) (i : ι) (τ : Fin 3 × Fin 3 → ι)
    (j : ℕ) (a b : Fin 3) (x : Site) : Observable :=
  (V i).X j * shift x ((V (τ (a,b))).X j)

def F (V : ι → PointSource n) (i : ι) (τ : Fin 3 × Fin 3 → ι)
    (A : Point 2 → Tensor) (k : ℕ) (t : ℝ) (j : ℕ) : Observable :=
  t ^ (2 + k) • ∑ a, ∑ b, ∑ x ∈ nodes t (n j),
    weight A t (n j) a b x • atom V i τ j a b x

def result (H : PointSource.Collection ι) (i : ι) (τ : Fin 3 × Fin 3 → ι)
    (A : Point 2 → Tensor) (k : ℕ) (t : ℝ) {m : ℕ}
    (l : Fin m → ι) (y : Config 2 m) : ℝ :=
  t ^ (2 + k) * ∫ u in unitShell, ∑ a, ∑ b,
    A u a b / 2 * H (m+2) (Fin.cons (τ (a,b)) (Fin.cons i l))
      (Fin.cons (t • u) (Fin.cons 0 y))

theorem large (hn : Tendsto n atTop atTop) (ht : 0 < t) :
    Tendsto (outer n t) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by norm_num : 0 < 16))
    (fraction_grows hn ht)

theorem small (n : ℕ → ℕ) (k : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, k * outer n t j ≤ n j := by
  have h : Tendsto (fun t : ℝ => k * (16*t)) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using (h₀.const_mul 16).const_mul (k : ℝ)
  filter_upwards [h.eventually_le_const zero_lt_one, self_mem_nhdsWithin] with t ht ht'
  filter_upwards with j
  unfold outer
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Nat.floor_le (mul_nonneg (show 0 < t from ht').le (Nat.cast_nonneg _)))
    (by norm_num : (0 : ℝ) ≤ 16)) (Nat.cast_nonneg k)).trans ?_
  rw [← mul_assoc (16 : ℝ), ← mul_assoc]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) ht

theorem measurable_location (t : ℝ) (N : ℕ) : Measurable (location t N) :=
  (Critical.measurable_translationSite (mesh N)).comp (show Measurable (fun u : Point 2 => t • u) by
    fun_prop)

theorem covers (hn : Tendsto n atTop atTop) (ht : 0 < t) :
    ∀ᶠ j in atTop, ∀ u ∈ unitShell, location t (n j) u ∈ nodes t (n j) := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have h₀ := ha.eventually_le_const (by linarith : 0 < t / 8)
  have h₁ := (PointSource.fraction_limit hn ht).eventually_const_le (by linarith : 3*t/4 < t)
  have h₂ := (PointSource.fraction_limit hn (by linarith : 0 < t/128)).eventually_le_const
    (by linarith : t/128 < t/64)
  filter_upwards [h₀, h₁, h₂] with j hj hj₁ hj₂ u hu
  have hl : t / 2 ≤ t * ‖u‖ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_iff_one_le_mul₀ (by norm_num : (0:ℝ) < 2)).mpr
        (by rw [mul_comm]; exact hu.1.trans (Scaling.Collision.Ring.radius_le_two_norm u))) ht.le
  have hh := mul_le_mul_of_nonneg_left ((Scaling.Collision.norm_le_radius u).trans hu.2) ht.le
  have he : |‖position (mesh (n j)) (location t (n j) u)‖ - ‖t • u‖| ≤ t / 8 :=
    (abs_norm_sub_norm_le _ _).trans
      ((ConstructiveQFT.Model.Ising3D.ScalingLimit.norm_latticePoint_translationSite_sub_le
        (mesh (n j)).property (t • u)).trans hj)
  rw [Infinity.site_norm, norm_smul, Real.norm_of_nonneg ht.le, abs_le] at he
  rw [nodes, Finset.mem_filter, mem_box_norm]
  constructor
  · rw [Nat.cast_mul, Nat.cast_ofNat]
    apply le_of_mul_le_mul_left _ (mesh (n j)).property
    rw [mul_left_comm]
    linarith
  · apply lt_of_mul_lt_mul_left _ (mesh (n j)).property.le
    rw [mul_left_comm]
    unfold inner
    linarith

theorem continuous_entry (hA : ContinuousOn A unitShell) (a b : Fin 3) :
    ContinuousOn (fun u => A u a b / 2) unitShell :=
  ((continuous_apply b).comp_continuousOn
    ((continuous_apply a).comp_continuousOn hA)).div_const _

theorem cell_integrable (hA : ContinuousOn A unitShell) (t : ℝ) (N : ℕ)
    (a b : Fin 3) (x : Site) :
    IntegrableOn (fun u => if location t N u = x then A u a b / 2 else 0) unitShell := by
  have he : MeasurableSet {u | location t N u = x} :=
    (measurableSet_singleton x).preimage (measurable_location t N)
  have hi : Integrable (fun u => A u a b / 2) (volume.restrict unitShell) :=
    (continuous_entry hA a b).integrableOn_compact compact_unitShell
  refine (hi.indicator he).congr (.of_forall fun u => ?_)
  by_cases h : location t N u = x <;> simp [Set.indicator, h]

theorem weight_sum {N : ℕ} (hA : ContinuousOn A unitShell)
    (hc : ∀ u ∈ unitShell, location t N u ∈ nodes t N)
    (a b : Fin 3) (f : Site → ℝ) :
    (∑ x ∈ nodes t N, weight A t N a b x * f x) =
      ∫ u in unitShell, A u a b / 2 * f (location t N u) := by
  simp only [weight, ← integral_mul_const]
  rw [← integral_finsetSum _ (fun x _ => (cell_integrable hA t N a b x).mul_const (f x))]
  refine setIntegral_congr_fun compact_unitShell.measurableSet fun u hu => ?_
  rw [Finset.sum_eq_single_of_mem (location t N u) (hc u hu)]
  · simp
  · intro x _ hx
    rw [ite_eq_right (Ne.symm hx), zero_mul]

def mass (A : Point 2 → Tensor) : ℝ :=
  1 + ∑ a, ∑ b, ∫ u in unitShell, |A u a b / 2|

theorem mass_pos (A : Point 2 → Tensor) : 0 < mass A :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)

theorem mass_le {N : ℕ} (hA : ContinuousOn A unitShell)
    (hc : ∀ u ∈ unitShell, location t N u ∈ nodes t N) :
    (∑ a, ∑ b, ∑ x ∈ nodes t N, |weight A t N a b x|) ≤ mass A := by
  unfold mass
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  let f (x : Site) : ℝ := if 0 ≤ weight A t N a b x then 1 else -1
  have he (x : Site) : |weight A t N a b x| = weight A t N a b x * f x := by
    unfold f
    split
    · rw [mul_one, abs_of_nonneg ‹_›]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge ‹_›)]
  have hf (x : Site) : |f x| = 1 := by unfold f; split <;> simp
  simp_rw [he]
  rw [weight_sum hA hc a b f]
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs, abs_mul, hf, mul_one] using
    norm_integral_le_integral_norm (μ := volume.restrict unitShell)
      (fun u => A u a b / 2 * f (location t N u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux
end
