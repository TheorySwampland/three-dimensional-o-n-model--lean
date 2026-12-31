module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Axis.Supply

/-! Convert all spin-window bounds to the level of the original row, at any prescribed positive fraction of the row width. -/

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

namespace Sequence

variable {i : ℕ}

theorem level_at (h : Row (s.β i) (s.law i)) (hδ : 0 < δ)
    (hr : 0 < r) (hr' : r ≤ s.n i) (hd : δ*s.n i ≤ r) :
    level (s.β i) r ≤ Real.sqrt ((1/δ)^3) * s.L i := by
  have hn : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hu : (s.n i:ℝ)/r ≤ 1/δ := (div_le_div_iff₀ hn hδ).mpr (by rwa [mul_comm,one_mul])
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (L_pos h).le)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (level_bound (Length.in_band h.band) hr hr').trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 3) (sq_nonneg _))

/-- A single thermal row can be used at every smaller spin window. -/
structure Window (s : Sequence ν) (i K A : ℕ) (C : ℝ) : Prop where
  row : Row (s.β i) (s.law i)
  read : Reader (s.β i) (s.n i) (s.l i)
  cap : 1 ≤ C
  first : 2 ≤ A
  last : 4*A ≤ s.n i
  lower : ∀ x ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i), s.L i ^ 2 ≤ C * s.pair i x y
  upper : ∀ x y, 32*(A:ℝ) ≤ ‖y-x‖ → s.pair i x y ≤ C * s.L i ^ 2
  legs : ∀ z ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i), 32*(A:ℝ) ≤ ‖y-z‖ →
    ∀ r : ℕ, 1 ≤ r → r ≤ 4*A → ∀ g : Flip,
      LegBound (s.β i) r (s.baseLeg i z y g) (C*s.L i) ∧
      LegBound (s.β i) r (s.outerLeg i z y g) (C*s.L i)

theorem window (b : Insertion.Base ν S hS p) (hs : s.Bounds) (ht : Turn s)
    (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ C, ∀ᶠ i in atTop, ∀ A : ℕ, 2 ≤ A → 4*A ≤ s.n i → δ*s.n i ≤ A → Window s i K A C := by
  obtain ⟨c,hc,hl⟩ := lower_pair b hs hK
  obtain ⟨B,hB,hb⟩ := s.upper_pair b hδ
  obtain ⟨D,hD,hd⟩ := supply b ht K
  let E := Real.sqrt ((1/δ)^3)
  have he : 0 ≤ E := Real.sqrt_nonneg _
  let C := 1 + c⁻¹ + B + D*E
  have hcap : 1 ≤ C := by unfold C; linarith only [inv_pos.mpr hc,hB,mul_nonneg hD.le he]
  refine ⟨C,?_⟩
  filter_upwards [s.rows b,hs.reader 1 le_rfl,hl,hb,hd] with i hi hr h₀ h₁ h₂ A ha ha' ha''
  rw [one_mul] at hr
  have hp := L_pos hi
  refine ⟨hi,hr,hcap,ha,ha',?_,?_,?_⟩
  · intro x hx y hy
    have hh := h₀ x hx y hy
    have hpos := (mul_pos hc (sq_pos_of_pos hp)).trans_le hh
    have hC : c⁻¹ ≤ C := by unfold C; linarith only [hB,mul_nonneg hD.le he]
    exact ((le_inv_mul_iff₀ hc).mpr hh).trans (mul_le_mul_of_nonneg_right hC hpos.le)
  · intro x y hxy
    have hC : B ≤ C := by unfold C; linarith only [inv_pos.mpr hc,mul_nonneg hD.le he]
    have hh : δ*s.n i ≤ ‖x-y‖ := by
      rw [norm_sub_rev]
      exact ha''.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 32)).trans hxy)
    exact (h₁ x y hh).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  · intro z hz y hy hzy r hR hR' g
    have hC : D*E ≤ C := by unfold C; linarith only [inv_pos.mpr hc,hB]
    have hh : D*level (s.β i) A ≤ C*s.L i := by
      refine (mul_le_mul_of_nonneg_left (level_at hi hδ (by omega) (by omega) ha'') hD.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC hp.le
    have hu := h₂ A ha (by omega) z hz y hy hzy r hR hR' g
    exact ⟨hu.1.weaken hh,hu.2.weaken hh⟩

namespace Window

variable {A : ℕ}

theorem pos (h : Window s i K A C) : 0 < C := zero_lt_one.trans_le h.cap

theorem pair_pos (h : Window s i K A C) (hx : x ∈ box (K*s.n i)) (hy : y ∈ box (K*s.n i)) :
    0 < s.pair i x y :=
  pos_of_mul_pos_right ((sq_pos_of_pos (L_pos h.row)).trans_le (h.lower _ hx _ hy)) h.pos.le

end Window
end Sequence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
