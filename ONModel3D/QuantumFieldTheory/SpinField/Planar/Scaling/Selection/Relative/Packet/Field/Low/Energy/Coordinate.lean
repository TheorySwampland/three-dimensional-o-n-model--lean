module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Energy.Reading
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-! The invariant part of the low band is finite dimensional. The
fixed readings separate it and their individual tail estimates give
a uniform norm estimate for its projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ}
variable {r : ℕ} (s : Setup v r) (u : Fin r → ℝ)

open Annulus.Symmetry (fixedEigen mem_eigen)
open Stress.Insertion.Radial (Lowest)
open NonGaussian (betaChi)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Annulus.Symmetry (sector sector_finite)

private theorem detect {ι : Type} [Fintype ι] (w : ι → space Q Δ)
    (h : ∀ x ∈ Annulus.Symmetry.fixed v.system v.orthogonal, (∀ i, ⟪x,w i⟫ = 0) → x ∈ (band Q Δ)ᗮ) :
    ∃ K ≥ (0:ℝ), ∀ x ∈ sector v.system v.orthogonal 3, ∀ B ≥ (0:ℝ),
      (∀ i, |⟪x,w i⟫| ≤ B) → ‖x‖ ≤ K * B := by
  let V := sector v.system v.orthogonal 3
  let : FiniteDimensional ℝ V := sector_finite ..
  let R : V →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => ⟪x.val,w i⟫
      map_add' := fun x y => funext fun i => inner_add_left _ _ _
      map_smul' := fun t x => funext fun i => real_inner_smul_left _ _ _ }
  have hi : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have ht := h x.val x.property.2 (fun i => congrFun hx i)
    exact Subtype.ext (inner_self_eq_zero.mp
      ((band Q Δ).inner_left_of_mem_orthogonal x.property.1 ht))
  obtain ⟨K,hK,hb⟩ := R.injective_iff_antilipschitz.mp hi
  refine ⟨K,hK.le,?_⟩
  intro x hx B hB h₁
  let y : V := ⟨x,hx⟩
  have hy := hb.le_mul_dist y 0
  rw [dist_zero_right,map_zero,dist_zero_right] at hy
  refine hy.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  exact (pi_norm_le_iff_of_nonneg hB).mpr (fun i => (Real.norm_eq_abs _).trans_le (h₁ i))

theorem prefix_fixed (N : ℕ) (f : (↥(box N) → A) → ℝ)
    (hf : (∑ n ∈ Finset.range (N+1), (piece (s.potential u) n).val) =
      (Hilbert.tests v.q).expand (box N) f) :
    (v.cylinder f).read v.system ∈ Annulus.Symmetry.fixed v.system v.orthogonal := by
  have hh (n : ℕ) : ∃ x : v.U.Sym v.fixed, (v.U.I v.fixed x).val = (piece (s.potential u) n).val :=
    v.U.slice_mem v.estimates n ⟨s.potential u,s.symmetric u⟩
  choose x hx using hh
  refine invariant v f (x := ∑ n ∈ Finset.range (N+1), x n) ?_
  simp only [map_sum,Submodule.coe_sum,hx,hf]

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ in
theorem low_bound (he : Outer v) :
    let _ := v.system.finite 3
    ∃ C ≥ (0:ℝ), ∀ (N : ℕ) (f : (↥(box N) → A) → ℝ),
      (∑ n ∈ Finset.range (N+1), (piece (s.potential u) n).val) =
        (Hilbert.tests v.q).expand (box N) f →
      ((N:ℝ)+1)^3 * ‖(band Q Δ).starProjection ((v.cylinder f).read v.system)‖ ≤ C := by
  intro
  obtain ⟨k,l,z,y,t,hz,_,hy,hb⟩ := Low.basis v.system v.orthogonal
  let w : Fin k ⊕ Fin l → space Q Δ := Sum.elim z y
  have hw : ∀ j, ∃ d : ℝ, 0 ≤ d ∧ d ≤ 3 ∧ w j ∈ fixedEigen v.system v.orthogonal d := by
    rintro (i|i)
    · exact ⟨3,by norm_num,le_rfl,hz i⟩
    exact ⟨_,(hy i).1,(hy i).2.1.le,(hy i).2.2⟩
  have hm (j) : w j ∈ band Q Δ ∧ ∃ C ≥ (0:ℝ), ∀ (N : ℕ) (f : (↥(box N) → A) → ℝ),
      (∑ n ∈ Finset.range (N+1), (piece (s.potential u) n).val) =
        (Hilbert.tests v.q).expand (box N) f →
      ((N:ℝ)+1)^3 * |⟪(v.cylinder f).read v.system,w j⟫| ≤ C := by
    obtain ⟨d,hd,hd',hw⟩ := hw j
    obtain ⟨a⟩ := he.observe hd' hw
    exact ⟨Stress.Insertion.Radial.band_mono hd' a.mode.band,
      s.entry u a (lowest (v := v) hν hS hp hQ hd' hw) hd⟩
  choose C hC htest using fun j => (hm j).2
  obtain ⟨K,hK,hk⟩ := detect (v := v) w fun x hx ht =>
    hb x hx (fun i => ht (.inl i)) (fun i => ht (.inr i))
  let B := ∑ j, C j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hC j
  refine ⟨K*B,mul_nonneg hK hB,?_⟩
  intro N f hf
  let X := (v.cylinder f).read v.system
  let P := (band Q Δ).starProjection
  let T := ((N:ℝ)+1)^3
  have hfix := s.prefix_fixed u N f hf
  have ht : P X ∈ Annulus.Symmetry.fixed v.system v.orthogonal := by
    intro g
    have hh := Annulus.Symmetry.action_starProjection v.system v.orthogonal 3 g X
    rw [show action v.system v.orthogonal g X = X from hfix g] at hh
    exact hh
  change T * ‖P X‖ ≤ K * B
  rw [← Real.norm_of_nonneg (show 0 ≤ T by unfold T; positivity),← norm_smul]
  have hsec : P X ∈ sector v.system v.orthogonal 3 :=
    ⟨(band Q Δ).starProjection_apply_mem _,ht⟩
  refine hk (T • P X) (Submodule.smul_mem _ _ hsec) B hB ?_
  intro i
  have hh := (band Q Δ).inner_left_of_mem_orthogonal (hm i).1
    ((band Q Δ).sub_starProjection_mem_orthogonal X)
  rw [inner_sub_left,sub_eq_zero] at hh
  change |⟪T • (band Q Δ).starProjection X,w i⟫| ≤ B
  rw [real_inner_smul_left,← hh,abs_mul,abs_of_nonneg (show 0 ≤ T by unfold T; positivity)]
  exact (htest i N f hf).trans (Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end
