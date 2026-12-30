module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Primitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A real input has a real radial label. The normal raising block is
real on each layer, so it detects reality of a primitive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion Translation)
open UniqueCFT.Geometry.Pulse (plane)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open Equator.Peak.Wall.Width (output output_injective)
open WallFilter.Action (Acts Moves)
open Cone (Rate)
open Filter Set
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {M : Translation H} {x y z w : H} {a d e t : ℝ}
local notation "T" => unitRadial J l p

variable {L : Ladder (layer (unitRadial J l p))} {i j : Fin 3}

open Thermal.Dose.Transport.Physical (Heated Stage)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Stress.Fixed (Observable)

variable {Θ : Conjugation H}

structure Reflects (Θ J : Conjugation H) (l : Flow (Motion H))
    (p : ℝ → H →L[ℂ] H) : Prop where
  heat : ∀ s > 0, ∀ x, Θ.act (p s x) = p s (Θ.act x)
  unit : ∀ x, Θ.act (unitRadial J l p x) = unitRadial J l p (Θ.act x)
  out : ∀ t x, Θ.act (output J l p t x) = output J l p t (Θ.act x)

theorem reflects {N : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {P : Set H} {Ω : H} {m : H →L[ℂ] H}
    (S : Stage N D P Ω J Θ l p) (q : Heated N D P Θ T m) : Reflects Θ J l p where
  heat _ hs := q.real_keeps (S.heat _ hs.le)
  unit := q.real_keeps q.keeps
  out t x := by
    rw [output,S.commute_scale,J.push_apply,S.commute_flip,
      q.real_keeps (S.heat _ zero_le_one),S.commute_flip]
    rfl

variable (hr : Reflects Θ J l p)
include hr

omit [CompleteSpace H] in
theorem label_real {u : Filter ℕ} {P : Fiber} {C : Frame P u} {N : ℕ → ℕ}
    {j : P.E → H} {X : ℕ → Observable} (hh : Heats J l p)
    (hj : ∀ z, Θ.act (j z) = j z) (ha : 0 < a) (hx : Represents C N j J l p a X x) :
    Θ.act x = x := by
  obtain ⟨z,hz,_⟩ := hx a le_rfl
  rw [div_self ha.ne',hh.radial_one] at hz
  apply output_injective hh a
  rw [← hr.out,← hz,hj]

theorem part_real (hx : Θ.act x = x) (d : ℝ) : Θ.act (part T d x) = part T d x := by
  rw [← Ray.part_conjugate hr.unit,hx]

theorem normal_real (hh : Heats J l p) (h : Acts M J l p L) (hx : x ∈ layer T d) :
    Θ.act (L.P d 2 x) = L.P d 2 (Θ.act x) := by
  have h₁ := (normal_rate hh h hx one_pos).conjugate Θ
  have h₂ : Rate p (Θ.act (output J l p 1 x)) (Θ.act (-(output J l p 1 (L.P d 2 x)))) := by
    rw [inv_one,one_smul] at h₁
    refine h₁.congr ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Cone.dual,Θ.push_apply,Θ.twice,hr.heat _ hs]
  rw [map_neg,hr.out,hr.out] at h₂
  have h₃ := normal_rate hh h (Ray.conjugate_mem hr.unit hx) one_pos
  rw [inv_one,one_smul] at h₃
  exact output_injective hh 1 (neg_injective (h₂.unique h₃))

theorem primitive_real (hh : Heats J l p) (h : Acts M J l p L) (hd : 0 < d)
    (hx : x ∈ layer T d) (hy : Θ.act (L.P d 2 x) = L.P d 2 x) : Θ.act x = x := by
  apply sub_eq_zero.mp
  refine L.injective hd ((layer T d).sub_mem (Ray.conjugate_mem hr.unit hx) hx) 2 ?_
  rw [map_sub,← normal_real hr hh h hx,hy,sub_self]

omit hr in
theorem primitive_bound (L : Ladder (layer T)) (hd : 1 ≤ d) (hx : x ∈ layer T d) :
    ‖x‖ ≤ ‖L.P d 2 x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [L.norm_sq hx]
  exact (le_mul_of_one_le_left (sq_nonneg _) (show 1 ≤ 2*d by linarith)).trans
    (le_add_of_nonneg_right (sq_nonneg _))

theorem solve (hh : Heats J l p) (hs : Levels T) (h : Acts M J l p L) {v : Fin 3 → H}
    (hv : Θ.act (v 2) = v 2) (hz : ∀ i, ∀ d ≤ 2, part T d (v i) = 0)
    (d : ℝ) (hc : L.Closed d (fun i => part T d (v i))) :
    ∃ z ∈ layer T (d-1), Θ.act z = z ∧ ‖z‖ ≤ ‖v 2‖ ∧
      ∀ i, part T d (v i) = L.P (d-1) i z := by
  by_cases hd : d ≤ 2
  · refine ⟨0,(layer T _).zero_mem,map_zero _,by simp,fun i => ?_⟩
    rw [map_zero,hz i d hd]
  have h₀ : 1 ≤ d-1 := by linarith
  have : FiniteDimensional ℂ (layer T (d-1)) := layer_finite hs.compact _
  obtain ⟨z,hl,he⟩ := L.primitive (by linarith : 0 < d)
    (fun i => part_mem T d (v i)) hc
  have hm : ‖z‖ ≤ ‖v 2‖ := (primitive_bound L h₀ hl).trans
    ((congrArg norm (he 2).symm).trans_le (part_norm T d (v 2)))
  refine ⟨z,hl,primitive_real hr hh h (by linarith) hl ?_,hm,he⟩
  rw [← he 2,part_real hr hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law
end
