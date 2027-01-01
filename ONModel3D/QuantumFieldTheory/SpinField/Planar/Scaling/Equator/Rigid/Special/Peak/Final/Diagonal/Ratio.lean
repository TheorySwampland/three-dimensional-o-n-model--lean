module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shrink the curvature window after the constants in
the remote comparison have been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r₀ v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
variable {B G : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {γ C₀ L M T : ℝ}
open Peak (Sample)
open Peak.Exchange (band band_mono)

variable {d e q θ C₁ : ℝ}

structure Small (r : Rates) (L T J γ δ : ℝ) : Prop where
  positive : 0 < γ
  small : γ ≤ r.b_x/8
  rate : (L+2)*γ ≤ r.b_x/32
  near : (L+2)*γ ≤ δ*r.b_x/8
  remote : (T+2)*γ ≤ δ*r.b_x/8
  contact : (J+2)*γ ≤ r.b_h/4

theorem Order.eventual (a : Order r d L) (hd : 0 < δ) (T J : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), Small r L T J γ δ := by
  have h (u : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ y in 𝓝[>] (0:ℝ), u*y ≤ b :=
    ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).const_mul u).eventually_le_const
      (by simpa using hb)
  have hi := div_pos (mul_pos hd a.positive) (by norm_num : (0:ℝ) < 8)
  filter_upwards [Ioc_mem_nhdsGT (div_pos a.positive (by norm_num : (0:ℝ) < 8)),
    h (L+2) (div_pos a.positive (by norm_num : (0:ℝ) < 32)),
    h (L+2) hi,h (T+2) hi,h (J+2) (div_pos a.sensor (by norm_num : (0:ℝ) < 4))]
    with γ h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁.1,h₁.2,h₂,h₃,h₄,h₅⟩

theorem Order.budget (a : Order r d L) (b : Small r L T J γ δ)
    (hm : 0 ≤ M) (hn : 80 ≤ r.b_x*M) :
    Budget L T J (r.b_x*M) (r.b_h*M) (γ*M) δ := by
  have hx := mul_le_mul_of_nonneg_right b.small hm
  refine ⟨hn,by linarith only [hx],?_,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right a.payment hm,hx,hn]
  · linarith only [mul_le_mul_of_nonneg_right b.rate hm,hn]
  · linarith only [mul_le_mul_of_nonneg_right b.near hm]
  · linarith only [mul_le_mul_of_nonneg_right b.remote hm]
  · linarith only [mul_le_mul_of_nonneg_right b.contact hm]

theorem Order.cut (a : Order r d L) (hm : 0 ≤ M)
    (hn : 80 ≤ r.b_x*M) : exp (4*(r.b_x*M))+1 ≤ exp (r.b₄*M) := by
  have he : 1 ≤ exp (4*(r.b_x*M)) := one_le_exp (by linarith only [hn])
  have h₁ : 2 ≤ exp (r.b_x*M) := by linarith only [hn,add_one_le_exp (r.b_x*M)]
  refine (show exp (4*(r.b_x*M))+1 ≤ exp (4*(r.b_x*M))*2 by linarith only [he]).trans
    ((mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right a.wide hm]

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
