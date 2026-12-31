module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Channel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a growing outer radius every individual entry of the
corrected tensor is a centered spin-invariant reading. The scalar
price need only be paid at one rate of our choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real NonGaussian MeasureTheory Stress.Fixed Set
open Rigid.Special.WallFilter (Reading)
open Selection.Observation.Estimate
open Discrete (Raw tensor)
open Selection.Speed (spacing)

variable {F : Frame} {U : Raw} {L B K C a r x M c : ℝ} {n : ℕ}

theorem tensor_read (hν : IsFreeBoundaryState betaChi F.ν) (hu : Construction.Mesh.Local F.ν U n B)
    (h : Located F.ν U F.t 1 K) (hL : 1 ≤ L) (i j : Fin 3) :
    Reading F.ν (L/64*exp F.t) (tensor (spacing F.t) U i j) := by
  refine ⟨(h.scalar i j).bounded.smul _,?_,?_⟩
  · have hm : Count.inner (exp F.t) 1 ≤ ⌊L/64*exp F.t⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL
        (by norm_num : (0:ℝ) ≤ 64)) (exp_pos _).le)
    intro σ τ he
    exact congrArg ((spacing F.t).val⁻¹^3 • ·)
      (h.support i j (fun z hz => he z (Critical.Cut.box_subset hm hz)))
  simp only [tensor,Pi.smul_apply,smul_eq_mul,integral_const_mul,
    Ward.entry_zero hν hu,mul_zero]

theorem outer_entries (hν : IsFreeBoundaryState betaChi F.ν)
    (hu : Construction.Mesh.Local F.ν U n B) (h : Located F.ν U F.t 1 K)
    (hL : 64 ≤ L) (ht : Ward.price₃ U (log (L/64)+F.t) ≤ K)
    (p : Primitive F.ν F.V (exp F.t) M c C r a F.A)
    (hl : L/64 ∈ Icc (exp (-(c*M))) (exp (c*M)))
    (hr : 0 ≤ r) (hb : C*a*(L/64)^r ≤ x) :
    let T := Count.corrected (spacing F.t) U F.A
    Entries (exp F.t) L (64^3*K+64^3*x) T ∧
    ∀ i j, Reading F.ν (L/64*exp F.t) (T i j) := by
  intro T
  have h₁ : (1:ℝ) ≤ L/64 := by linarith only [hL]
  have h₂ : 0 < L := by linarith only [hL]
  have ha := (p.reading _ hl).mono
    (div_le_self (show 0 ≤ L/64*exp F.t by positivity) one_le_two)
  have hA : IsScalarProbe F.A := ⟨ha.bounded,⟨_,ha.support⟩,p.scalar.invariant⟩
  have hs (i j) : IsScalarProbe (T i j) := by
    have hx : IsScalarProbe (tensor (spacing F.t) U i j) := (h.scalar i j).smul _
    unfold T Count.corrected
    split
    · exact hx.add (hA.smul _)
    exact hx.add .zero
  have hy (i j) : Reading F.ν (L/64*exp F.t) (T i j) := by
    have hv := tensor_read hν hu h (by linarith only [hL] : 1 ≤ L) i j
    unfold T Count.corrected
    split
    · exact hv.add (ha.smul _)
    exact hv.add (Reading.zero ..)
  refine ⟨⟨hs,fun i j => (hy i j).support,Count.corrected_budget h₂ ht
    (fun i j => (h.scalar i j).bounded) ha.bounded ?_⟩,hy⟩
  have hm := p.price _ hl
  rw [max_eq_left (rpow_le_rpow_of_exponent_le h₁ (neg_le_self hr))] at hm
  refine (mul_le_mul_of_nonneg_left hm (pow_nonneg h₂.le 3)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 64^3))
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
