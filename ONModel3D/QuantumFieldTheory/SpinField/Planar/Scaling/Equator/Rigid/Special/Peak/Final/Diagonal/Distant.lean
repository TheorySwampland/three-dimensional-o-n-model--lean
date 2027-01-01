module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exponent for the remote marks is permitted
to depend on the chosen frame rates. The curvature exponent
is chosen later. -/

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
variable {d : Point 2} {B G : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {γ C₀ L M T : ℝ}
open Peak (Sample)
open Peak.Exchange (band band_mono)

def Outside (o : Scene hν hS hp) (r : Rates) (γ K ε : ℝ) (z : Sample) :=
  let M := o.depth z.L z.R z.j
  ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Peak.Exchange.band (γ*M),
    Remote (o.frame r z.L z.R z.j) (o.window r z.L z.R z.j) t s
      (exp (r.b_x*M/16)) (exp (K*(γ*M))) ε

def Distant (o : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∀ r, o.Room r δ C₀ →
    ∃ K ≥ (1:ℝ), ∃ ε > (0:ℝ), ∀ᶠ γ in 𝓝[>] (0:ℝ), o.Late (Outside o r γ K ε)

theorem outer (hk : 1 ≤ K) (hg : 0 < γ) (hx : K*γ ≤ r.b_x/16) {N η : ℝ}
    (hη : 0 < η) (hr : Far.Estimate o r K ε γ N η) :
    o.Late (Outside o r γ (K+1) ε) := by
  have hm : ∀ᶠ M : ℝ in atTop, K*(o.R.K+2) ≤ exp (γ*M) :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hg)).eventually_ge_atTop _
  have hu : o.Late fun z => N ≤ z.depth ∧ z.ν ≤ η := ⟨N,η,hη,fun _ _ h₁ h₂ => ⟨h₁,h₂⟩⟩
  refine (hu.and ((Scene.Late.depth o o.threshold).and (Rate.late o hm))).mono ?_
  rintro z hz ⟨⟨hn,hv⟩,hd,hp⟩
  obtain ⟨hM,hz₀,_⟩ := Scene.interior hz hd
  have he := (Rate.cost_upper hz hM hz₀ hk hp).2
  let M := o.depth z.L z.R z.j
  intro t ht s hs c hc hc' y hy
  have hh : exp (K*γ*M) ≤ ‖c‖ := (exp_le_exp.mpr
    (show K*γ*M ≤ r.b_x*M/16 by linarith only [mul_le_mul_of_nonneg_right hx hM])).trans hc
  refine (hr z hz hn hv t ht s hs c hh hc' y hy).trans ?_
  rw [mul_comm (o.size z),mul_assoc K γ M]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem distant (h : Far.General o) : Distant o := by
  obtain ⟨d,hd,C,hC,h⟩ := h
  refine ⟨d,hd,C,hC,fun r hr => ?_⟩
  obtain ⟨K,hk,ε,he,hh⟩ := h r hr
  have hp := zero_lt_one.trans_le hk
  refine ⟨K+1,by linarith only [hk],ε,he,?_⟩
  filter_upwards [hh,Ioc_mem_nhdsGT (div_pos
    (div_pos hr.annulus.1 (by norm_num : (0:ℝ) < 16)) hp)] with γ hg hγ
  obtain ⟨N,η,hη,hv⟩ := hg
  exact outer hk hγ.1 ((le_div_iff₀' hp).mp hγ.2) hη hv

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
