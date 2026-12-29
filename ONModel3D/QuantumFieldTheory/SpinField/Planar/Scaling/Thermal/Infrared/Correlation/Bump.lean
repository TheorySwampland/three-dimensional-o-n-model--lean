module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Window
public import NonzeroQFT.HankelBump

/-! A concrete choice of the two test dipoles. The outer legs are
above height ten and the inner supports avoid the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

open QFTInfra.CFT Stress Stress.Geometry
open FirstZero.Ball (reading)

open Stress.Insertion.Radial (Good)
variable {u v : Plane} {r : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)

def location (r : ℝ) : Point 2 := Pi.single 2 r

def bump (r : ℝ) : RealTest := unitBumpTest (location r) (1/256) (by norm_num)

theorem bump_at (r : ℝ) : IsUnitBumpAt (bump r) (location r) (1/256) :=
  isUnitBumpAt_unitBumpTest _ _ _

theorem bump_pos (r : ℝ) : ∃ x, 0 < bump r x := by
  by_contra! hn
  have he : ⇑(bump r) = fun _ => 0 := funext fun x => le_antisymm (hn x) ((bump_at r).nonneg _)
  have hh := (bump_at r).mass
  rw [he,integral_zero] at hh
  exact zero_ne_one hh

theorem bump_range (hr : 0 ≤ r) {x : Point 2} (hx : x ∈ tsupport ⇑(bump r)) :
    r - 1/256 ≤ ‖x‖ ∧ ‖x‖ ≤ r + 1/256 := by
  have hh := Metric.mem_closedBall.mp (closure_minimal
    (bump_at r).support Metric.isClosed_closedBall hx)
  have hd := (abs_le.mp ((abs_norm_sub_norm_le x (location r)).trans_eq
    (dist_eq_norm ..).symm |>.trans hh))
  rw [location,Pi.norm_single,Real.norm_of_nonneg hr] at hd
  constructor <;> linarith only [hd.1,hd.2]

theorem active {s : ℝ} (hr : 0 ≤ r) (hs : r + 2/256 < s) : Active (bump r,bump s) := by
  refine ⟨⟨⟨(bump_at _).hasCompactSupport,(bump_at _).nonneg⟩,
    ⟨(bump_at _).hasCompactSupport,(bump_at _).nonneg⟩⟩,Set.disjoint_left.mpr ?_,?_⟩
  · intro x hx hy
    have hm := (bump_range hr hx).2
    have hn := (bump_range (by linarith : 0 ≤ s) hy).1
    linarith only [hm,hn,hs]
  obtain ⟨x,hx⟩ := bump_pos r
  obtain ⟨y,hy⟩ := bump_pos s
  exact ⟨![x,y],mul_pos hx hy⟩

def outer : Dipole := (bump 12,bump 16)
def interior : Dipole := (bump (1/64),bump (1/32))

theorem windows : Windows outer interior := by
  have hb {r : ℝ} (hr : 0 ≤ r) {x : Point 2} (hx : ‖x‖ < r - 1/256 ∨ r + 1/256 < ‖x‖) :
      bump r x = 0 := by
    by_contra hh
    have hm := bump_range hr (x := x) (subset_closure hh)
    exact hx.elim (not_lt_of_ge hm.1) (not_lt_of_ge hm.2)
  refine ⟨active (by norm_num) (by norm_num),?_,active (by norm_num) (by norm_num),?_,?_⟩
  · intro x hx
    exact ⟨hb (by norm_num : (0:ℝ) ≤ 12) (.inl (by linarith only [hx])),
      hb (by norm_num : (0:ℝ) ≤ 16) (.inl (by linarith only [hx]))⟩
  · intro x hx
    exact ⟨hb (by norm_num : (0:ℝ) ≤ 1/64) (.inr (by linarith only [hx])),
      hb (by norm_num : (0:ℝ) ≤ 1/32) (.inr (by linarith only [hx]))⟩
  exact ⟨hb (by norm_num : (0:ℝ) ≤ 1/64) (.inl (by norm_num)),
    hb (by norm_num : (0:ℝ) ≤ 1/32) (.inl (by norm_num))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
