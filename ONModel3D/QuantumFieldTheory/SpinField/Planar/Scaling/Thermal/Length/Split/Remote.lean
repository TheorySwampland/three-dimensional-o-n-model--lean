module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Oscillation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Background

/-! Ordinary comparison and a double-insertion estimate on the
enlarged cube. The outer charge enters only through its envelope
at the outer scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open StatisticalMechanics PhaseDiagram NonGaussian Bridge NearLeg
open Dipole.Label (Far)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Collision (State)
open Collision.Fusion (A B)
open Return (Active)

variable {D c K a : ℝ} {ν : State} {p j : ℕ} {x y w : Site}

theorem remote (hc : 0 < c) (hd : Density D c) (p L : ℕ) :
    ∃ K > (0:ℝ), ∀ (β : Band) (j : ℕ), p ≤ j → (2:ℝ)^j * m β ≤ D →
      ∀ x w : Site, Far (4*2^(j-p)) x w → x-w ∈ box (L*2^j) →
      Remote (XY.freeState β) x K (g β j) w := by
  obtain ⟨H,hH,hh⟩ := Density.magnetic_lower hc hd L
  have hP := pointDecayConstant_pos
  let U := pointDecayConstant * (↑(2^p:ℕ):ℝ)^3
  have hU : 0 < U := by unfold U; positivity
  refine ⟨max (pointDecayConstant*H) (U/c),by positivity,?_⟩
  intro β j hj hw x w hf hbox
  let ν := XY.freeState β
  have hν : Active ν := Active.band β
  have hg : 0 < g β j := hν.axial_pos _
  constructor
  · have hu : g β j ≤ pointDecayConstant * A ν (2^j) :=
      Record.Axis.regular_upper hν.regular (one_le_pow₀ one_le_two)
    refine hu.trans ((mul_le_mul_of_nonneg_left (hh β j hw _ hbox) hP.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (hν.twoPoint_nonneg _)
  · have hs : (↑(2^j:ℕ):ℝ) ≤ (↑(2^p:ℕ):ℝ) * ‖x-w‖ := by
      rw [← dist_eq_norm]
      have h : (↑(2^(j-p):ℕ):ℝ) ≤ dist x w :=
        le_trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))) hf
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg ((2:ℕ)^p)))
      rw [← Nat.cast_mul,← pow_add,Nat.add_sub_of_le hj]
    have hl : c * A ν (2^j) ≤ g β j := hd β β.property _ (one_le_pow₀ one_le_two)
      (by simpa only [Nat.cast_pow,Nat.cast_two] using hw)
    have hu : twoPoint ν (x-w) ≤ U * A ν (2^j) :=
      Ratio.Window.point_density hν (by positivity) (by positivity) hs
    refine hu.trans ((mul_le_mul_of_nonneg_left ((le_div_iff₀' hc).mpr hl) hU.le).trans ?_)
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hg.le

theorem diagonal {G ρ : ℝ} (hν : Active ν) (hj : p ≤ j)
    (hx : Far (4*2^(j-p)) x w) (hy : Far (4*2^(j-p)) y w)
    (hu : Remote ν x K G w) (hv : Remote ν y K G w) :
    fourPoint ν x y w w ≤ 8 * ((2:ℝ)^p)^ρ * K * G * width ν ρ j := by
  have hs : B ν (2^(j-p)) ≤ ((2:ℝ)^p)^ρ * width ν ρ j := by
    have he : (2:ℝ)^j / 2^(j-p) = 2^p := by
      rw [div_eq_iff (by positivity),← pow_add,Nat.add_sub_of_le hj]
    have h := Long.Range.dyadicWeight_scale (B ν) ρ (Nat.sub_le j p)
    rw [he] at h
    exact (Long.Range.self_le_dyadicWeight ..).trans h
  have h := Return.Label.local_pair hν hx hy
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at h
  rw [fourPoint_swap]
  have hw := hν.width_pos ρ j
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
    (add_le_add hu.upper hv.upper)
    (add_nonneg (hν.twoPoint_nonneg _) (hν.twoPoint_nonneg _)) (by positivity)).trans_eq ?_)
  ring

theorem outer (hc : 0 < c) (hd : Density D c) (M : ℕ) (A ρ : ℝ) (ha : 0 < a) :
    ∃ (J : ℕ) (K T : ℝ), 0 < K ∧ 0 < T ∧ ∀ (β : Band) (i j : ℕ),
      i + J ≤ j → (2:ℝ)^j * m β ≤ D → ∀ z, ∀ e ∈ ends a A j z,
      ∀ w ∈ move z (box (M*2^i)), Remote (XY.freeState β) e.1 K (g β j) w ∧
      fourPoint (XY.freeState β) e.1 e.2 w w ≤ T * g β j * width (XY.freeState β) ρ j := by
  obtain ⟨p,L,hgeom⟩ := annulus M A ha
  obtain ⟨K,hK,hr⟩ := remote hc hd p L
  refine ⟨p,K,8 * ((2:ℝ)^p)^ρ * K,hK,by positivity,?_⟩
  intro β i j hij hm z e he w hw
  have hj : p ≤ j := by omega
  obtain ⟨hx,hy⟩ := (Finset.mem_filter.mp he).2
  obtain ⟨hx,hx'⟩ := hgeom i j hij e.1 z hx w hw
  obtain ⟨hy,hy'⟩ := hgeom i j hij e.2 z hy w hw
  have h := hr β j hj hm e.1 w hx hx'
  exact ⟨h,diagonal (Active.band β) hj hx hy h (hr β j hj hm e.2 w hy hy')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
