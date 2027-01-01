module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Pressure.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A signed difference of two discrete fields is small in both the uniform and total magnetic units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

structure Close (ν : Construction.Mesh.Grid.Law) (i : ℕ) (B r : ℝ) (p₀ p₁ : Site → ℝ) : Prop where
  positive : 0 < Report.unit ν i
  radius : r ∈ Ioc (0:ℝ) 1
  nonneg : 0 ≤ p₀
  base : ∀ z, p₀ z ≤ B / Report.unit ν i
  point : ∀ z, |p₁ z-p₀ z| ≤ r / Report.unit ν i
  total : ∀ I : Finset Site, (∑ z ∈ I, |p₁ z-p₀ z|) * Report.unit ν i / (i:ℝ)^3 ≤ r

def plus (p₀ p₁ : Site → ℝ) (z : Site) := max (p₁ z-p₀ z) 0

theorem plus_le (p₀ p₁ : Site → ℝ) (z : Site) : plus p₀ p₁ z ≤ |p₁ z - p₀ z| :=
  max_le (le_abs_self _) (abs_nonneg _)

theorem plus_diff (p₀ p₁ : Site → ℝ) : plus p₀ p₁ - plus p₁ p₀ = p₁ - p₀ := by
  funext z
  simp only [Pi.sub_apply,plus]
  rcases le_total (p₀ z) (p₁ z) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero]
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),zero_sub,neg_sub]

theorem Close.exponential (h : Close ν i B r p₀ p₁) (hp : Pressure.Finite ν i (B+4) 4 C)
    (hn : 0 ≤ h₀) (hh : ∀ z, h₀ z ≤ |p₁ z-p₀ z|) (I : Finset Site) :
    Price.mean I p₀ (Price.envelope (r/2) (Price.probe I h₀)) ≤ C+C := by
  have hr := h.radius.1
  have hi := h.positive
  let b := (4/r) • h₀
  have hb : 0 ≤ b := smul_nonneg (by positivity : (0:ℝ) ≤ 4/r) hn
  have hu (z : Site) : (p₀+b) z ≤ (B+4)/Report.unit ν i := by
    rw [Pi.add_apply,add_div]
    refine add_le_add (h.base z) ?_
    exact (mul_le_mul_of_nonneg_left ((hh z).trans (h.point z)) (by positivity :
      0 ≤ 4/r)).trans_eq (by field_simp)
  have hv : (∑ j : ↥I, b j.val)*Report.unit ν i/(i:ℝ)^3 ≤ 4 := by
    rw [Finset.sum_coe_sort I b]
    simp only [b,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_assoc,mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 4/r)).trans_eq
      (div_mul_cancel₀ 4 hr.ne')
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun j _ => hh j) hi.le) (by positivity)).trans (h.total I)
  obtain ⟨h₁,h₂⟩ := hp I _ _ h.nonneg hb hu hv
  have h₃ := Price.weight_bounded I b
  have h₄ := Price.weight_bounded I (-b)
  refine (Price.mean_mono I p₀ (Price.envelope_bounded (Price.probe_bounded I h₀) _)
    (h₃.add h₄) ?_).trans ?_
  · intro ξ
    have he : Price.probe I b ξ = 2/(r/2) * Price.probe I h₀ ξ := by
      simp only [Price.probe,b,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
      rw [show 2/(r/2) = 4/r by ring]
    have hy : Price.probe I (-b) ξ = -Price.probe I b ξ := by
      simp only [Price.probe,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
    rw [Price.envelope,Pi.add_apply,Price.weight_eq_exp,Price.weight_eq_exp,hy,he]
    simpa only [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2/(r/2))] using
      Real.exp_abs_le (2/(r/2)*Price.probe I h₀ ξ)
  rw [Price.mean_add I _ h₃ h₄]
  exact add_le_add h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
