module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Projection
import Mathlib.Tactic.Positivity

/-! The span of constants and local translation differences is preserved
by the common cube and color average, with its original layer budget. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter MeasureTheory Reference
open Meet.Restart
open Meet.Reading (Hilbert event Reverse.posterior)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {p q : Letters A} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    (h : Symmetric β p) (hK : Respects β K)

variable {hh : Homogeneous p} {k : ℕ} {d D : ℝ}

theorem Symmetric.rotate_shifts (hp : ∀ V x, 0 < entries p V x) (hk : 1 ≤ k) (hd : 0 < d)
    {V : Hilbert p} (hv : Couple.Shifts hh (2*k) d D V) (a : Group3) :
    Couple.Shifts hh (2*k) d D ((h.action hK).operator a⁻¹ V) := by
  obtain ⟨c,b,hb,he⟩ := hv
  let U := h.action hK
  let e := U.index a⁻¹ 1
  refine ⟨c,fun v => rotate β a (b (e.symm v)),fun v =>
    h.rotate_decays hp a (by omega) (hb _),?_⟩
  rw [he,map_add,map_smul,Layer.Cubic.operator_unit,map_sum]
  refine congrArg (fun X : Hilbert p => c • (Hilbert.tests p).one + X) (Fintype.sum_equiv e _ _ fun u => ?_)
  dsimp only
  rw [map_sub,Layer.Cubic.operator_shift,h.rotate_summed hK a hk hd (hb u),Equiv.symm_apply_apply]
  rfl

theorem mean_shifts {I : Type} [Fintype I] [Nonempty I] (hk : 1 ≤ k) (hd : 0 < d)
    {V : I → Hilbert p} (hv : ∀ i, Couple.Shifts hh (2*k) d D (V i)) :
    Couple.Shifts hh (2*k) d D ((Fintype.card I:ℝ)⁻¹ • ∑ i, V i) := by
  choose c b hb he using hv
  let s : ℝ := (Fintype.card I:ℝ)⁻¹
  have hs : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  let B (u : ↥(box 1)) := ∑ i, b i u
  have hl (u : ↥(box 1)) : summed p (s • B u) = s • ∑ i, summed p (b i u) := by
    rw [summed_scale,summed_sum (fun i _ => hb i u) hd hk]
  refine ⟨s*(∑ i, c i),fun u => s • B u,fun u => ?_,?_⟩
  · have h₁ := (Decays.sum (S := univ) (fun i _ => hb i u) (by omega)).scale s
    rw [sum_const,card_univ,nsmul_eq_mul,abs_of_pos (inv_pos.mpr hs),inv_mul_cancel_left₀ hs.ne'] at h₁
    exact h₁
  simp only [he,sum_add_distrib,← sum_smul,smul_add,mul_smul,hl,map_smul,← smul_sub,map_sum,← sum_sub_distrib]
  rw [sum_comm,← smul_sum]

theorem Symmetric.project_shifts (hp : ∀ V x, 0 < entries p V x) (hk : 1 ≤ k) (hd : 0 < d)
    {V : Hilbert p} (hv : Couple.Shifts hh (2*k) d D V) :
    Couple.Shifts hh (2*k) d D (h.projection hK V) := by
  rw [h.project]
  exact mean_shifts hk hd (h.rotate_shifts hK hp hk hd hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
