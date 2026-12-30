module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Expansion.Contraction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Separable

/-! Express each tensor in the thermal rows as a Bochner mixture with a uniform second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Lattice

section

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Root.Gaussian (valid controlled_channel)
open Root.Gaussian.Work (contraction_net)
open Grid.Net (variancePrice capacity)
open Response.Root (affine)
open Equator.Rigid.Special.Axis.Divergence.Field (vector vector_ae)
open scoped Topology InnerProductSpace ENNReal

local notation "Ω" => SpinConfiguration 2
variable (W : Grid.Window) (H : Grid.Marks) {k : ℕ}
    {ℓ M : ℝ} (b : Length.Band)

def sample (k : ℕ) (b : Length.Band) (ℓ M : ℝ) (i j : Fin 3) (t : Grid.Net.Public H) :=
  let T := Grid.Net.table W (XY.freeState b) H k ℓ M t
  Grid.centered (XY.freeState b) (Response.Root.root (XY.freeState b) M
    (affine (Grid.entry i j) T) T)

theorem measurable_sample (k : ℕ) (ℓ M : ℝ) (i j : Fin 3) :
    Measurable (fun x : Grid.Net.Public H × Ω => sample W H k b ℓ M i j x.1 x.2) := by
  have ht := Grid.Net.measurable_table W (XY.freeState b) H k ℓ M
  exact Response.Root.measurable_centered_with (XY.freeState b) ht
    (V := fun t => affine (Grid.entry i j) (Grid.Net.table W (XY.freeState b) H k ℓ M t))
    (Response.Root.measurable_affine ht (Grid.entry i j))

def cost (W : Grid.Window) (k : ℕ) (M : ℝ) : ℝ :=
  3 * (180*2/4096) * Grid.momentPrice (Signal.rate (variancePrice W k))
    (max 2 (variancePrice W k)) (capacity k) 2 * M^24

theorem sample_bound (hk : 4 ≤ (k:ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (i j : Fin 3) (ω : Grid.Net.Public H) :
    MemLp (sample W H k b ℓ M i j ω) 2 (XY.freeState b).toMeasure ∧
      lpNorm (sample W H k b ℓ M i j ω) 2 (XY.freeState b).toMeasure ≤ cost W k M := by
  have hk' : 1 ≤ (k:ℝ) := by linarith
  have hB : 1 ≤ max 2 (variancePrice W k) := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  obtain ⟨_,_,hv⟩ := valid W (XY.freeState b) H ℓ hk' hM
  have hT := Grid.Net.measurable_table W (XY.freeState b) H k ℓ M
  have hV := Response.Root.bounded_affine (hv.regular ω).center hM
    (by norm_num : (0:ℝ) ≤ 2) (Grid.entry_bound i j)
  have hm := (Response.Root.measurable_root_with (XY.freeState b) hT
    (Response.Root.measurable_affine hT (Grid.entry i j))).comp
      (measurable_const (a := ω) |>.prodMk measurable_id)
  have hh := Root.Gaussian.Volume.centered_bound (p := 2) (μ := XY.freeState b)
    (I := Grid.Net.Index k M) (T := Grid.Net.table W (XY.freeState b) H k ℓ M ω)
    (Signal.rate_pos (variancePrice W k)) hB hM (by norm_num : (0:ℝ) ≤ 180*2)
    hV (by decide) (Grid.Net.channels hk' hM)
    (fun u => controlled_channel W b _ hk hℓ (H.range ω.2.2 u.1).2 _ _ _ _)
    (fun i _ _ => controlled_channel W b _ hk hℓ (H.range ω.2.2 i).2 _ _ _ _)
    (fun u => controlled_channel W b _ hk hℓ (H.range ω.2.2 u.1).2 _ _ _ _) hm
  simp only [Nat.cast_ofNat] at hh
  exact hh

theorem average (hk : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (i j : Fin 3) (σ : Ω) :
    Grid.Net.reading W (XY.freeState b) H k ℓ M σ i j =
      (k:ℝ)^3 * ℓ⁻¹^3 *
        ∫ t, sample W H k b ℓ M i j t σ ∂(Grid.Net.law H).toMeasure := by
  have hs : (Grid.Net.reading W (XY.freeState b) H k ℓ M σ).IsSymm := Grid.tensor_symmetric _ _
  have ht : (Grid.Net.reading W (XY.freeState b) H k ℓ M σ).trace = 0 := Grid.tensor_trace _ _
  rw [← Grid.contraction_entry hs ht]
  exact contraction_net (Detect.Row.of_band b) W H hk hM (Grid.entry_symmetric i j) (Grid.entry_trace i j) σ

end

section

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Root.Gaussian (valid controlled_channel)
open Root.Gaussian.Work (contraction_net)
open Grid.Net (variancePrice capacity)
open Response.Root (affine)
open Equator.Rigid.Special.Axis.Divergence.Field (vector vector_ae)
open scoped Topology InnerProductSpace ENNReal

local notation "Ω" => SpinConfiguration 2
variable (W : Grid.Window) (H : Grid.Marks) {k : ℕ}
    {ℓ M : ℝ} (b : Length.Band)

open Stress.Shear.Net.Law (strong_of_dist)

variable {A : Type} [MeasurableSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem strong {X : A → Ω → ℝ} {Y : A → Lp ℝ 2 μ}
    (hX : Measurable (fun p : A × Ω => X p.1 p.2))
    (he : ∀ a, ∀ᵐ ω ∂μ, Y a ω = X a ω) : StronglyMeasurable Y := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let : MeasurableSpace.CountablyGenerated Ω := inferInstance
  let : SecondCountableTopology (Lp ℝ 2 μ) := inferInstance
  apply strong_of_dist
  intro Z
  have hm : Measurable (fun p : A × Ω => (X p.1 p.2 - Z p.2) ^ 2) :=
    (hX.sub ((Lp.stronglyMeasurable Z).measurable.comp measurable_snd)).pow_const _
  have hh := hm.stronglyMeasurable.integral_prod_right' (ν := μ)
  have hi (a : A) : dist (Y a) Z = Real.sqrt (∫ ω, (X a ω - Z ω) ^ 2 ∂μ) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine congrArg Real.sqrt (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (Y a) Z, he a] with ω hs hy
    rw [hs, Pi.sub_apply, hy, Real.inner_apply, sq]
  simp_rw [hi]
  exact hh.measurable.sqrt

omit [IsProbabilityMeasure μ] in
theorem vector_norm {X : Ω → ℝ} (hx : MemLp X 2 μ) :
    ‖vector μ X‖ = lpNorm X 2 μ := by
  have he : vector μ X = hx.toLp X := Lp.ext ((vector_ae hx).trans hx.coeFn_toLp.symm)
  rw [he,Lp.norm_toLp,toReal_eLpNorm]

theorem vector_integrable {π : Measure A} [IsProbabilityMeasure π] {X : A → Ω → ℝ}
    (hm : Measurable fun y : A × Ω => X y.1 y.2)
    {c : ℝ} (hb : ∀ a, MemLp (X a) 2 μ ∧ lpNorm (X a) 2 μ ≤ c) :
    Integrable (fun a => vector μ (X a)) π := by
  refine Integrable.of_bound
    (strong hm (fun a => vector_ae (hb a).1)).aestronglyMeasurable c (.of_forall fun a => ?_)
  exact (vector_norm (hb a).1).trans_le (hb a).2

theorem square_pair {π : Measure A} [IsProbabilityMeasure π] {X : A → Ω → ℝ}
    (hm : Measurable fun y : A × Ω => X y.1 y.2)
    {c : ℝ} (hb : ∀ a, MemLp (X a) 2 μ ∧ lpNorm (X a) 2 μ ≤ c) :
    MemLp (fun y : A × Ω => X y.1 y.2) 2 (π.prod μ) := by
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hs := hm.pow_const 2
  refine (integrable_prod_iff hs.aestronglyMeasurable).mpr
    ⟨.of_forall fun a => (hb a).1.integrable_sq,?_⟩
  refine Integrable.of_bound hs.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (c^2) (.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have he : (∫ ω, (X a ω)^2 ∂μ) = lpNorm (X a) 2 μ ^ 2 := by
    rw [← vector_norm (hb a).1,← real_inner_self_eq_norm_sq,
      Equator.Rigid.Special.Axis.Divergence.Field.vector_inner (hb a).1 (hb a).1]
    simp only [sq]
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact he.trans_le (pow_le_pow_left₀ lpNorm_nonneg (hb a).2 _)

end

section

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Root.Gaussian (valid controlled_channel)
open Root.Gaussian.Work (contraction_net)
open Grid.Net (variancePrice capacity)
open Response.Root (affine)
open Equator.Rigid.Special.Axis.Divergence.Field (vector vector_ae)
open scoped Topology InnerProductSpace ENNReal

local notation "Ω" => SpinConfiguration 2
variable (W : Grid.Window) (H : Grid.Marks) {k : ℕ}
    {ℓ M : ℝ} (b : Length.Band)

variable {A : Type} [MeasurableSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure A} [IsProbabilityMeasure P]

theorem mixture {X : A → Ω → ℝ} (hm : Measurable fun y : A × Ω => X y.1 y.2)
    {c : ℝ} (hb : ∀ a, MemLp (X a) 2 μ ∧ lpNorm (X a) 2 μ ≤ c) {Y : Ω → ℝ} (hy : MemLp Y 2 μ)
    {s : ℝ} (he : ∀ σ, Y σ = s * ∫ a, X a σ ∂P) :
    vector μ Y = s • ∫ a, vector μ (X a) ∂P := by
  apply ext_inner_left ℝ
  intro Z
  have hm' : MemLp (fun y : A × Ω => Z y.2) 2 (P.prod μ) :=
    (Lp.memLp Z).comp_measurePreserving measurePreserving_snd
  have hi := hm'.integrable_mul (square_pair hm hb)
  rw [real_inner_smul_right,← integral_inner (vector_integrable hm hb)]
  have hp (x : Ω → ℝ) (hx : MemLp x 2 μ) :
      ⟪Z,vector μ x⟫_ℝ = ∫ σ, Z σ * x σ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [vector_ae hx] with σ h
    rw [h,Real.inner_apply]
  simp_rw [hp Y hy,fun a => hp (X a) (hb a).1]
  rw [integral_integral_swap hi,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [he,integral_const_mul,mul_left_comm]

theorem vector_sample (hk : 4 ≤ (k:ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (i j : Fin 3) {Y : Ω → ℝ} (hy : Continuous Y) {s : ℝ}
    (he : ∀ σ, Y σ = s * Grid.Net.reading W (XY.freeState b) H k ℓ M σ i j) :
    vector (XY.freeState b).toMeasure Y =
      (s * ((k:ℝ)^3 * ℓ⁻¹^3)) •
        ∫ t, vector (XY.freeState b).toMeasure (sample W H k b ℓ M i j t)
          ∂(Grid.Net.law H).toMeasure := by
  refine mixture (measurable_sample W H b k ℓ M i j) (sample_bound W H b hk hℓ hM i j)
    (hy.memLp_of_hasCompactSupport (.of_compactSpace _)) (fun σ => ?_)
  rw [he,average W H b hk hM,← mul_assoc]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Lattice
end
