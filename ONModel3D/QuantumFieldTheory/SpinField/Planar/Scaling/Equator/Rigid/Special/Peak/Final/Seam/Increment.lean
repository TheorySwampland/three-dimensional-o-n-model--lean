module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An exponential bound for a signed field increment on every remaining volume. -/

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

theorem probe_sub (D : Finset Site) (a b : Site → ℝ) :
    Price.probe D (a-b) = Price.probe D a - Price.probe D b := by
  funext ξ
  simp only [Price.probe,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem envelope_sub (hr : 0 < r) (X Y : Observable) :
    Price.envelope r (X-Y) ≤ Price.envelope (r/2) X + Price.envelope (r/2) Y := by
  intro ξ
  simp only [Price.envelope,Pi.sub_apply,Pi.add_apply]
  have hu : 0 < 2/r := by positivity
  have he : 2/(r/2) = 2/r*2 := by ring
  rw [he,mul_assoc,mul_assoc]
  rcases le_total |X ξ| |Y ξ| with h|h
  · exact le_add_of_nonneg_of_le (exp_pos _).le
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((abs_sub ..).trans (by linarith only [h])) hu.le))
  exact le_add_of_le_of_nonneg
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((abs_sub ..).trans (by linarith only [h])) hu.le)) (exp_pos _).le

theorem Close.increment (h : Close ν i B r p₀ p₁) (hp : Pressure.Finite ν i (B+4) 4 C)
    (D : Finset Site) :
    Price.mean D p₀ (fun ξ => |exp (Price.probe D (p₁-p₀) ξ)-1|) ≤ r*(4*C) := by
  have he := h.exponential hp (h₀ := plus p₀ p₁) (fun _ => le_max_right ..) (plus_le p₀ p₁) D
  have hh := h.exponential hp (h₀ := plus p₁ p₀) (fun _ => le_max_right ..)
    (fun z => (plus_le p₁ p₀ z).trans_eq (abs_sub_comm ..)) D
  apply Price.Exponential.increment
  refine ⟨h.radius,Price.probe_bounded ..,?_⟩
  rw [← plus_diff p₀ p₁,probe_sub]
  have h₁ := Price.probe_bounded D (plus p₀ p₁)
  have h₂ := Price.probe_bounded D (plus p₁ p₀)
  have h₃ := Price.envelope_bounded h₁ (r/2)
  have h₄ := Price.envelope_bounded h₂ (r/2)
  refine (Price.mean_mono D _ (Price.envelope_bounded (h₁.sub h₂) r)
    (h₃.add h₄) (envelope_sub h.radius.1 _ _)).trans ?_
  rw [Price.mean_add D _ h₃ h₄]
  linarith only [he,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
