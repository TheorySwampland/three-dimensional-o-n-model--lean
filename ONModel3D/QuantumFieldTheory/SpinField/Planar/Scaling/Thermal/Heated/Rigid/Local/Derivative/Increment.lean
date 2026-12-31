module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Score

/-! Control both even displacements by testing the corresponding signed leg at the midpoint. The same inequality supplies the initial lower bound and the two comparison coefficients at a selected pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

namespace Derivative

variable {i A : ℕ} {d : Fin 3} {j : ℕ} {v : ℤ} {H : ℝ}

namespace Setup

variable (h : Setup s i K A x y C H δ)
include h

theorem increment_bound (d : Fin 3) (hj : 2 ≤ j) (hj' : j ≤ A) (hv : |v| ≤ (j:ℤ))
    (hu : (x + shift d v = x + vector d j ∧ z = x + vector d (2*j)) ∨
      (x + shift d v = x - vector d j ∧ z = x - vector d (2*j))) :
    |s.ratio i z y - s.ratio i x y| ≤ C*H*score s i x y d j v*((j:ℝ)/s.n i) := by
  have hz : z ∈ box ((K+1)*s.n i) := by
    rcases hu with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact h.region.endpoint d hj'
    · rw [sub_eq_add_neg]
      refine (h.region.shifted ?_).1
      rw [norm_neg,vector_norm]
      exact_mod_cast (show 2*j ≤ 3*A by omega)
  have h₀ : vector d j ∈ box j := mem_box_norm.mpr (vector_norm _ _).le
  obtain ⟨hp,hp'⟩ := h.sharp d hj hj' hv
  have hs := (hp' _ (probe_continuous _) (probe_depends (Cut.box_subset
    (show j ≤ 4*j by omega) h₀))).trans
    (mul_le_mul_of_nonneg_left (h.bound _ (Length.in_band h.window.row.band) j hj _ h₀) hp)
  unfold legAt at hs
  rw [h.window.increment d j h.region.start h.region.second hz hu] at hs
  have hq := h.window.lower _ hz _ h.region.second
  have hc := h.window.pos
  have hl := Sequence.L_pos h.window.row
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hl)
  calc
    _ ≤ |s.ratio i z y - s.ratio i x y| * (C*s.pair i z y) :=
      mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    _ ≤ C * (2 * |s.ratio i z y - s.ratio i x y| * s.pair i z y) := by
      have hh := h.window.pair_pos hz h.region.second
      linarith only [mul_nonneg (mul_pos hc hh).le (abs_nonneg (s.ratio i z y - s.ratio i x y))]
    _ ≤ C*(price s i x y d j v*(H*level (s.β i) (4*j))) := mul_le_mul_of_nonneg_left hs hc.le
    _ = _ := by
      rw [show C*(price s i x y d j v*(H*level (s.β i) (4*j))) =
        C*H*(price s i x y d j v * level (s.β i) (4*j)) by ring,← h.score_mul d hj v]
      ring

theorem start (d : Fin 3) (hr : 2 ≤ r) (hr' : r ≤ A)
    (hf : ε * r / s.n i < |s.ratio i (x+vector d (2*r)) y - s.ratio i x y|) :
    ε / (C*H) ≤ score s i x y d r r := by
  have hh := h.increment_bound (v := r) (z := x+vector d (2*r)) d hr hr' (by simp) (.inl ⟨rfl,rfl⟩)
  rw [mul_div_assoc] at hf
  have h₀ : 0 < (r:ℝ)/s.n i := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (s.pos _))
  rw [div_le_iff₀' (mul_pos h.window.pos h.probe_pos)]
  exact le_of_mul_le_mul_right (hf.le.trans hh) h₀

theorem compare (d : Fin 3) (hj : 2 ≤ j) (hj' : j ≤ A)
    (hz : z = x+vector d (2*j) ∨ z = x-vector d (2*j)) :
    ∃ v : ℤ, |v| ≤ (j:ℤ) ∧
      |s.ratio i z y - s.ratio i x y| ≤ C*H*score s i x y d j v*((j:ℝ)/s.n i) := by
  rcases hz with hz | hz
  · exact ⟨j,by simp,h.increment_bound d hj hj' (by simp) (.inl ⟨rfl,hz⟩)⟩
  · refine ⟨-(j:ℤ),by simp,h.increment_bound d hj hj' (by simp) (.inr ⟨?_,hz⟩)⟩
    rw [shift_neg,sub_eq_add_neg]
    rfl

end Setup
end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
