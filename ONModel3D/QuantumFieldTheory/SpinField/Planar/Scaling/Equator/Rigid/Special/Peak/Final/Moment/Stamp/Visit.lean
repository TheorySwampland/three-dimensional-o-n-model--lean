module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At every mesh used by the screening hypothesis the logarithmic
mesh position remains inside the original physical window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}


open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

open Selection.Speed (spacing)
open Stress.Fixed.Construction.Response (mesh mesh_val)
variable {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp} {O : Set (FieldLaw 2)} {j : Peak.Sample}

theorem visit
    (h : Fine r s.initial.g μ e σ Λ)
    (hz : ∀ t ∈ Icc j.L j.R, series ν S p₀ t ∈ O)
    (hd : 5 ≤ margin r (s.depth j.L j.R j.j)) (hb : 0 < B)
    (hh : |log B| ≤ margin r (s.depth j.L j.R j.j)) :
    Shelter.Visit ν S p₀ O (Unit.frame (s.frame r j.L j.R j.j) B)
      (shifted r (s.depth j.L j.R j.j) B).f := by
  let M := s.depth j.L j.R j.j
  have hm : 0 ≤ M := h.sufficient hd
  have hl : M ≤ j.j-j.L := (min_le_right ..).trans (min_le_left ..)
  have hr : M ≤ j.R-j.j := (min_le_right ..).trans (min_le_right ..)
  have hf : r.b_f*M ≤ M/100 := by
    linarith only [hm,mul_le_mul_of_nonneg_right h.width hm,
      mul_le_mul_of_nonneg_right h.slow_outer hm]
  change 5 ≤ r.b_f*M/100 at hd
  intro k hk hk'
  change exp ((j.j:ℝ)+log B) ≤ k at hk
  change (k:ℝ) ≤ 4*(exp (r.b_f*M)/B)*exp ((j.j:ℝ)+log B) at hk'
  have hi := (exp_pos _).trans_le hk
  have ht : j.L ≤ log k :=
    (le_log_iff_exp_le hi).mpr ((exp_le_exp.mpr (show j.L ≤ (j.j:ℝ)+log B by
      linarith only [hl,hm,(abs_le.mp hh).1,(h.stages hm).2.2.2])).trans hk)
  have he : log k ≤ j.R := by
    rw [log_le_iff_le_exp hi]
    refine hk'.trans ?_
    rw [exp_add,exp_log hb,show 4*(exp (r.b_f*M)/B)*(exp (j.j:ℝ)*B) =
      4 * (exp (r.b_f*M)*exp (j.j:ℝ)) by field_simp,← exp_add]
    have h₄ : (4:ℝ) ≤ exp 4 := (by norm_num : (4:ℝ) ≤ 4+1).trans (add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [hf,hr,hd]
  have hs : spacing (log k) = mesh k := by
    refine Subtype.ext ?_
    change exp (-log k) = (mesh k).val
    rw [exp_neg,exp_log hi,mesh_val (Nat.cast_pos.mp hi)]
  simpa only [series,Function.comp_apply,hs] using hz _ ⟨ht,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
