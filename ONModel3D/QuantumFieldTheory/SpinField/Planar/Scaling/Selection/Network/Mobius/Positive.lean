module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Mirror
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reflection positivity for tables on one side of a plane, and the Cauchy
inequality which follows from it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter
open Critical.Interaction (Kernel)
open Stress (position magneticExtension)
open Stress.Fixed (Observable IsBoundedObservable)
open Equator.Rigid (axialUnit normalizedKernel)
open Collision (cell)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)
open scoped Topology

namespace Table

variable {Δ s : ℝ} {U V : Set (Point 2)} {S T : Table}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {a : ℕ → Spacing}

theorem tracks_cell (ha : Vanishing a) (U : Set (Point 2)) : Tracks a (fun i => cell (a i)) U := by
  intro x _
  have h := Equator.Magnetic.rounded_limit ha (n := 1) (Y := fun _ _ => x) tendsto_const_nhds
  exact tendsto_pi_nhds.mp h 0

theorem apart_above (hU : ∀ x ∈ U, s < x 2) : Disjoint U (turn s '' U) := by
  refine Set.disjoint_left.mpr fun x hx ⟨y,hy,he⟩ => ?_
  have h₁ := hU x hx
  have h₂ := hU y hy
  rw [← he,turn_height] at h₁
  linarith only [h₁,h₂]

/-- Reflection positivity above the plane. -/
theorem positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p) (hT : T ∈ Clean U) (hU : ∀ x ∈ U, s < x 2) :
    0 ≤ value (normalizedKernel Q) (T * reflect s T) := by
  obtain ⟨V,hV,hT⟩ := clean_finite hT
  obtain ⟨a,ha,hl⟩ := hQ
  have hU' : ∀ x ∈ (V : Set (Point 2)), s < x 2 := fun x hx => hU x (hV hx)
  let k (i : ℕ) : ℤ := 2 * ⌊s / (a i).val⌋
  have hk : Tendsto (fun i => (a i).val * k i) atTop (𝓝 (2*s)) := by
    refine (tendsto_const_nhds (x := 2*s)).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
      (show Tendsto (fun i => 2 * (a i).val) atTop (𝓝 0) by
        simpa only [mul_zero] using ha.const_mul 2)
    have hi := (a i).property
    have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le (s / (a i).val)) hi.le
    have h₂ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (s / (a i).val)) hi
    rw [mul_div_cancel₀ s hi.ne'] at h₁ h₂
    rw [Real.dist_eq,abs_le]
    simp only [k,Int.cast_mul,Int.cast_ofNat]
    constructor <;> linarith only [h₁,h₂,hi]
  refine ge_of_tendsto' (pair_limit hν hS hp ha hl hT hT (apart_above hU') (tracks_cell ha _)
    (tracks_cell ha _) hk) fun i => ?_
  let X := sample (axialUnit hν (a i)).val (cell (a i)) T
  have hX : IsBoundedObservable X := sample_bounded _ _ T
  refine (Threshold.reflected hν).1.axis 2 (k i) (cell (a i) '' V) ?_ ?_ X
    ⟨hX.1,?_,sample_depends hT fun x hx => ⟨x,hx,rfl⟩⟩
  · exact V.finite_toSet.image _
  rotate_left
  · obtain ⟨C,hC⟩ := hX.2
    exact .of_bound hX.1.aestronglyMeasurable C (.of_forall hC)
  · rintro _ ⟨x,hx,rfl⟩
    have h : ⌊s / (a i).val⌋ ≤ ⌊x 2 / (a i).val⌋ :=
      Int.floor_le_floor (div_le_div_of_nonneg_right (hU' x hx).le (a i).property.le)
    change 2 * ⌊s / (a i).val⌋ ≤ 2 * ⌊x 2 / (a i).val⌋
    omega

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p)
    (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)

include hK

theorem value_swap (hS : S ∈ Clean U) (hT : T ∈ Clean V) (hd : Disjoint U (turn s '' V)) :
    value (normalizedKernel Q) (S * reflect s T) = value (normalizedKernel Q) (T * reflect s S) := by
  have h := value_reflect hK s (clean_mul hS (clean_reflect s hT) hd)
  rw [map_mul,reflect_twice,mul_comm] at h
  exact h.symm

include hν hS hp hQ

omit hK in
/-- Reflection positivity below the plane. -/
theorem positive_below (hT : T ∈ Clean U) (hU : ∀ x ∈ U, x 2 < s) :
    0 ≤ value (normalizedKernel Q) (T * reflect s T) := by
  have h := positive hν hS hp hQ (clean_reflect s hT) (s := s) (by
    rintro _ ⟨x,hx,rfl⟩
    rw [turn_height]
    linarith only [hU x hx])
  rwa [reflect_twice,mul_comm] at h

/-- The Cauchy inequality for two tables on the same side of the plane. -/
theorem cauchy (hS' : S ∈ Clean U) (hT : T ∈ Clean U) (hU : ∀ x ∈ U, x 2 < s) :
    value (normalizedKernel Q) (S * reflect s T)^2 ≤
      value (normalizedKernel Q) (S * reflect s S) *
        value (normalizedKernel Q) (T * reflect s T) := by
  have hd : Disjoint U (turn s '' U) := by
    refine Set.disjoint_left.mpr fun x hx ⟨y,hy,he⟩ => ?_
    have h₁ := hU x hx
    have h₂ := hU y hy
    rw [← he,turn_height] at h₁
    linarith only [h₁,h₂]
  have hs := value_swap hK hS' hT hd
  have hq (t : ℝ) : 0 ≤ value (normalizedKernel Q) (S * reflect s S) * (t*t) +
      (2 * value (normalizedKernel Q) (S * reflect s T)) * t +
        value (normalizedKernel Q) (T * reflect s T) := by
    have h := positive_below hν hS hp hQ
      (add_mem (Submodule.smul_mem _ t hS') hT) hU
    have he : (t • S + T) * reflect s (t • S + T) = (t*t) • (S * reflect s S) +
        t • (S * reflect s T) + (t • (T * reflect s S) + T * reflect s T) := by
      simp only [map_add,map_smul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,mul_smul]
      abel
    rw [he] at h
    simp only [map_add,map_smul,smul_eq_mul] at h
    rw [← hs] at h
    linarith only [h]
  have h := discrim_le_zero hq
  rw [discrim] at h
  linarith only [h]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
