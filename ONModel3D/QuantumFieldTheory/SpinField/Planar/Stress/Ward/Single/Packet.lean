module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compressed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Head
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Weak

/-! Scale about the stress center. The marked spin then belongs to a fixed
annulus and the exterior is measured by a contracted radial vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

open Stress.Geometry Insertion.Contact

variable {u : Point 2} {q : ℝ}

theorem transition_width (hu : u ∈ transition) :
    1/16 ≤ radius u ∧ radius u ≤ 1/8 := by
  have h₁ := gate_derivative_inner (p := 0) (k := 4) hu
  rw [sub_zero, show width 4 = 1/16 by norm_num [width]] at h₁
  refine ⟨h₁,le_of_not_gt fun hh => ?_⟩
  have he : fderiv ℝ mask =ᶠ[𝓝 u] 0 := by
    filter_upwards [continuous_radius.continuousAt.eventually_const_lt hh] with v hv
    have hp : mask =ᶠ[𝓝 v] fun _ => 1 := by
      filter_upwards [continuous_radius.continuousAt.eventually_const_lt hv] with w hw
      rw [mask, WardFlux.gate, sub_zero]
      exact radialCut_one_of_le (show 2 * shellSize 4 ≤ radius w by
        rw [show 2*shellSize 4 = 1/8 by norm_num [shellSize]]
        exact hw.le)
    rw [hp.fderiv_eq]
    simp
  exact notMem_tsupport_iff_eventuallyEq.mpr he hu

def near (u : Point 2) : Point 2 := -((2:ℝ) • u)

def outer (u : Point 2) (w : Word) : Config 2 w.length :=
  fun j => (2:ℝ) • (w.outer j - u)

theorem near_shell (hu : u ∈ transition) : Insertion.Contact.Shell (near u) := by
  obtain ⟨ha,hb⟩ := transition_width hu
  unfold near Insertion.Contact.Shell
  rw [radius_neg, radius_smul (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> linarith

theorem outer_injective (u : Point 2) (w : Word) : Function.Injective (outer u w) :=
  fun _ _ he => w.outer_distinct
    (sub_left_inj.mp (smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) he))

theorem outer_far (hu : u ∈ transition) (w : Word) (j : Fin w.length) :
    1 < radius (outer u w j) := by
  rw [outer, radius_smul (by norm_num)]
  have he (z : Point 2) : radius z = ‖WithLp.toLp 2 z‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  have h : radius (w.outer j) ≤ radius (w.outer j - u) + radius u := by
    simp only [he, WithLp.toLp_sub]
    exact norm_le_norm_sub_add _ _
  linarith [(transition_width hu).2,w.outside j]

private theorem read_compressed (hc : G.IsConformal (fun _ => Δ)) (hu : u ∈ transition)
    (hq : 0 < q) (hq' : q < 1/16) (A : Tensor) (i : Fin 2) (w : Word) :
    ⟪packet G Δ B q A i (near u), Compressed.moved G Δ u w⟫_ℝ =
      (energy Δ w.length 2 / w.scale Δ) *
        splitStress G Δ B q A 0 (.inl ∘ Fin.cons i w.label) (Fin.cons (near u) (outer u w)) := by
  let b := external w.label (outer_injective u w) (outer_far hu w)
  have he : Compressed.moved G Δ u w =
      (energy Δ w.length 2 * (b.scale Δ / w.scale Δ)) • vector G Δ b := by
    rw [vector_eq_state]
    rfl
  have houter : b.outer = outer u w := external_outer _ _ _
  rw [he, real_inner_smul_right, packet_inner hc (triple_good (near_shell hu) hq hq'), houter]
  have hb := (b.scale_pos Δ).ne'
  have eq (c d v : ℝ) : c * (b.scale Δ / d) * ((b.scale Δ)⁻¹ * v) = c / d * v := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    field_simp
  exact eq _ _ _

private theorem move_half (hc : G.IsConformal (fun _ => Δ)) (hu : u ∈ transition)
    (hq : 0 < q) (hq' : q < 1/16) (A : Tensor) (B : ℝ) (i : Fin 2) (w : Word) :
    splitStress G Δ B ((1/2)*q) A u (.inl ∘ Fin.cons i w.label) (Fin.cons 0 w.outer) =
      (1/2:ℝ) ^ (-((w.length+1:ℕ):ℝ)*Δ-3) *
        splitStress G Δ B q A 0 (.inl ∘ Fin.cons i w.label) (Fin.cons (near u) (outer u w)) := by
  have hi : Function.Injective (Fin.cons (near u) (outer u w)) := by
    refine Fin.cons_injective_iff.mpr ⟨?_,outer_injective _ _⟩
    rintro ⟨j,hj⟩
    have he := outer_far hu w j
    rw [hj] at he
    linarith [(near_shell hu).2]
  have hd : ∀ j, q < radius ((Fin.cons (near u) (outer u w) : Config 2 (w.length+1)) j) := by
    intro j
    refine Fin.cases ?_ (fun b => ?_) j
    · rw [Fin.cons_zero]
      linarith [(near_shell hu).1]
    · rw [Fin.cons_succ]
      linarith [outer_far hu w b]
  have he := move_split hc (by norm_num : (0:ℝ) < 1/2) hq A B (Fin.cons i w.label) hi hd u
  have hv : (fun j => (1/2:ℝ) •
      (Fin.cons (near u) (outer u w) : Config 2 (w.length+1)) j + u) = Fin.cons 0 w.outer := by
    funext j
    cases j using Fin.cases <;>
      norm_num [near, outer, smul_neg, smul_smul]
  rw [hv] at he
  exact he

theorem split_compressed (hc : G.IsConformal (fun _ => Δ)) (hu : u ∈ transition)
    (hq : 0 < q) (hq' : q < 1/16) (A : Tensor) (i : Fin 2) (w : Word) :
    radialFactor Δ w.point *
      splitStress G Δ B ((1/2)*q) A u (.inl ∘ Fin.cons i w.label) (Fin.cons 0 w.outer) =
      (2:ℝ)^(3+Δ) * ⟪packet G Δ B q A i (near u), Compressed.moved G Δ u w⟫_ℝ := by
  have he : (1/2:ℝ) ^ (-((w.length+1:ℕ):ℝ)*Δ-3) =
      (2:ℝ) ^ (3+Δ) * energy Δ w.length 2 := by
    rw [one_div, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), energy_eq Δ _ (by norm_num),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    push_cast
    ring
  rw [read_compressed hc hu hq hq', move_half hc hu hq hq', he,
    show radialFactor Δ w.point = (w.scale Δ)⁻¹ from rfl]
  ring

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}

open Shear.Single (ordered)
open Insertion.Radial

def pairingValue (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (i : Fin 2) (a b : Fin 3) (u : Point 2) (w : Word) : ℝ :=
  correlator G Δ i w.label (Matrix.single a b 1) u w.point

theorem pairing_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (hu : u ∈ transition) (i : Fin 2) (a b : Fin 3) (w : Word) :
    Tendsto (fun q => (2:ℝ)^(3+Δ) *
      ⟪packet (magneticExtension K₀) Δ B q (part a b) i (near u),
        Compressed.moved (magneticExtension K₀) Δ u w⟫_ℝ) (𝓝[>] 0)
      (𝓝 (pairingValue (ordered K₀ Δ B) Δ i a b u w)) := by
  have hd : Function.Injective (Fin.cons u (Fin.cons 0 w.outer)) :=
    double_distinct (transition_inside hu).1 (transition_inside hu).2 w.good
  have hp := (Shear.single_of_scaling hν hS h (part a b) B (Fin.cons i w.label)
    (p := (u,Fin.cons 0 w.outer)) hd).comp (tendsto_width (by norm_num : (0:ℝ) < 1/2))
  have hl : (Fin.cons (.inl i) (.inl ∘ w.label) : Fin (w.length + 1) → Fin 2 ⊕ Tensor) =
      .inl ∘ Fin.cons i w.label := (Fin.comp_cons _ _ _).symm
  rw [pairingValue, correlator, Shear.Single.ordered_head, hl, Shear.Single.head_eq_single]
  refine (hp.const_mul _).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)] with q hq
  exact split_compressed (magneticExtension_conformal hν hS h) hu hq.1 hq.2 _ i w

theorem pairing_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (a b : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 2, ∀ u ∈ transition, ∀ {ι : Type} [Fintype ι]
      (w : ι → Word) (c : ι → ℝ),
      |∑ j, c j * pairingValue (ordered K₀ Δ B) Δ i a b u (w j)| ≤
        C * ‖combine w c (vector (magneticExtension K₀) Δ)‖ := by
  let H := magneticExtension K₀
  have hc := magneticExtension_conformal hν hS h
  have hm (m) (l : Fin m → Fin 2) (x : Config 2 m) (_hx : Function.Injective x) :
      H m (.inl ∘ l) x = K₀ m l x := congrFun (magneticExtension_spin _ _ _) x
  have hb := boundedOrbit hν hS h hm hc
  have hh : Buffered H Δ := by
    obtain ⟨C,hC,hu⟩ := buffered_insert hν hS h hm hc
    exact ⟨C,hC,fun z hz i => hu z hz.1 hz.2 i Index⟩
  have hp := Shear.profile_of_scaling hν hS h hc (hm 4) (part a b) B
  obtain ⟨C,hC,hp⟩ := packet_bound hc hh (part a b) hp
  refine ⟨(2:ℝ)^(3+Δ) * C, by positivity, ?_⟩
  intro i u hu ι _ w c
  have ht := tendsto_finsetSum (Finset.univ : Finset ι)
    fun j _ => (pairing_tendsto hν hS h B hu i a b (w j)).const_mul (c j)
  refine le_of_tendsto ht.abs ?_
  filter_upwards [hp] with q hq
  let v := packet H Δ B q (part a b) i (near u)
  have he : (∑ j, c j * ((2:ℝ)^(3+Δ) * ⟪v,Compressed.moved H Δ u (w j)⟫_ℝ)) =
      (2:ℝ)^(3+Δ) * ⟪v, combine w c (Compressed.moved H Δ u)⟫_ℝ := by
    simp only [combine, inner_sum, real_inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  erw [he, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^(3+Δ)), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul
    (hq i _ (near_shell hu)) (Compressed.moved_bound hc hb (transition_width hu).2 w c)
    (norm_nonneg _) hC.le)) (by positivity)

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
