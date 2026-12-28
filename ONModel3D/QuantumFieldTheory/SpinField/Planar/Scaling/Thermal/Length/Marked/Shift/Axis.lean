module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Transport

/-! The integer midpoint inequality passes to the same continuous
profile along the original heated row. Positivity propagates from
one marked radius to arbitrarily large radii in that row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Filter StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Decay.Flat (mesh mesh_vanishing)
open Critical.Drop (axial)
open Return (Family Schedule Origin rowUnit rowUnit_eq rateAt_limit)
open FirstZero.Return (Tail)
open Reheat (profile distance distance_limit position_axis)
open scoped Topology

variable {D c r : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2} {E : Set ℕ}
    {U : Tail} {P : FieldLaw 2}

theorem profile_one (hF : Family s F) (hd : Axis s E c) (hu : E ∈ U.val) :
    c ≤ profile (F U) 1 := by
  obtain ⟨a,ha,he,hl⟩ := hF.realize (U := U) hu
  have ht := rateAt_limit (b := s.b ∘ a) (v := s.u ∘ a) (s.grows.comp ha) hl zero_lt_one
    (Eventually.of_forall fun _ => (one_mul _).symm)
  apply ge_of_tendsto ht
  filter_upwards [ha.eventually hd,he] with i hi hi'
  have hh := mul_le_mul_of_nonneg_left (hi hi')
    (sq_nonneg (rowUnit (s.b (a i)) (mesh (s.u (a i)))).val)
  rwa [mul_left_comm,rowUnit_eq,mul_one] at hh

theorem midpoint (h : Origin D P) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    profile P (x+y)^2 ≤ profile P x * profile P (x+2*y) := by
  obtain ⟨b,u,hu,_,_,hl⟩ := h
  let a (i) := mesh (u i)
  let m (i) := distance (a i) x
  let n (i) := distance (a i) y
  let w (i) := (rowUnit (b i) (a i)).val^2
  have ht (k : ℕ → ℕ) {t : ℝ} (hp : 0 < t)
      (hk : Tendsto (fun i => (a i).val * k i) atTop (𝓝 t)) :
      Tendsto (fun i => w i * axial (XY.freeState (b i)) (k i)) atTop (𝓝 (profile P t)) := by
    have hn : (Pi.single 0 t : Point 2) ≠ 0 := fun hz =>
      hp.ne' (by simpa using congrFun hz 0)
    exact point_limit hu hl hn (position_axis hk)
  have hm : Tendsto (fun i => (a i).val * m i) atTop (𝓝 x) :=
    distance_limit (mesh_vanishing hu) hx
  have hn : Tendsto (fun i => (a i).val * n i) atTop (𝓝 y) :=
    distance_limit (mesh_vanishing hu) hy
  have hm' := ht (fun i => m i+n i) (add_pos hx hy)
    ((hm.add hn).congr fun i => by rw [Nat.cast_add,mul_add])
  have hn' := ht (fun i => m i+2*n i) (show 0 < x+2*y by positivity)
    ((hm.add (hn.const_mul 2)).congr fun i => by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_two,mul_add,mul_left_comm (2:ℝ)])
  refine le_of_tendsto_of_tendsto' (hm'.pow 2) ((ht m hx hm).mul hn') fun i => ?_
  rw [mul_pow,mul_mul_mul_comm,← sq]
  exact mul_le_mul_of_nonneg_left
    ((free_regular (in_band (b i).property)).axial_logConvex (m i) (n i)) (sq_nonneg _)

theorem positive (h : Origin D P) (hp : 0 < profile P 1) (hr : 0 < r) :
    0 < profile P r := by
  have hg (n : ℕ) : 0 < profile P ((3/2:ℝ)^n) := by
    induction n with
    | zero => simpa only [pow_zero] using hp
    | succ n ih =>
      let t := (3/2:ℝ)^n
      have ht : 0 < t := by unfold t; positivity
      have hm := midpoint h (half_pos ht) (half_pos ht)
      rw [add_halves,show t/2+2*(t/2) = (3/2:ℝ)^(n+1) by rw [pow_succ]; unfold t; ring] at hm
      exact pos_of_mul_pos_right ((sq_pos_of_pos ih).trans_le hm)
        (ih.le.trans (h.antitone (half_pos ht) (half_le_self ht.le)))
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 3/2)).eventually_ge_atTop r).exists
  exact (hg n).trans_le (h.antitone hr hn)

theorem profile_pos (hF : Family s F) (hc : 0 < c) (hd : Axis s E c)
    (hu : E ∈ U.val) (hr : 0 < r) : 0 < profile (F U) r :=
  positive (hF.origin U) (hc.trans_le (profile_one hF hd hu)) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
