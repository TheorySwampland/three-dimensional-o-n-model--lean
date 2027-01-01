module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The central kernel is uniformly controlled on all admissible charts. The
prescribed power of the observation radius is fixed before shrinking the law
neighborhood for the outer shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

open Peak Peak.Curvature
variable {δ C₀ γ : ℝ} {G : Rig ν}
variable {β : ℝ}

theorem physical (s : Scene hν hS hp) (h : Well s 4096) :
    CentralAt s 100 := by
  obtain ⟨β,hβ,hb⟩ := floor hν
  obtain ⟨δ,hδ,C₀,hC₀,hh⟩ := h.screens hβ
  obtain ⟨G,hG⟩ := ready s
  obtain ⟨U,hU⟩ := tariff G
  obtain ⟨N,hn⟩ := degree G.V.exponent.1
  obtain ⟨A,hA,ha⟩ := modulus (8*N)
  have hn' : 0 < N := by linarith only [hn.large]
  refine ⟨min δ (1/4),⟨lt_min hδ.1 (by norm_num),(min_le_left ..).trans hδ.2⟩,
    C₀,hC₀,fun r hr => ?_⟩
  have hi := Scene.relax hr (min_le_right ..) hC₀
  have hp := hr.annulus.1
  filter_upwards [hh r (Scene.relax hr (min_le_left ..) le_rfl),
    Ioo_mem_nhdsGT (show 0 < r.b_x/(2*N) by positivity)] with γ hg hγ
  obtain ⟨C,_,R,hR,hs⟩ := hg
  let K := max (max U C) (s.R.K+2)
  have hu : U ≤ K := le_max_of_le_left (le_max_left ..)
  have hc : C ≤ K := le_max_of_le_left (le_max_right ..)
  have hk := hU.mono hu
  have hv : 2*γ*N ≤ r.b_x := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2*N)).mp hγ.2]
  have hl : 2*γ ≤ r.b_x := (le_mul_of_one_le_right (by linarith only [hγ.1])
    (by linarith only [hn.large] : 1 ≤ N)).trans hv
  have he := range hG hi hk hc (le_max_right ..) hn hv hl hb hR hs
  obtain ⟨c,hd⟩ := cap K A R
  refine ⟨c,by linarith only [hd.large],he.mono ?_⟩
  intro z _ hz
  exact hz.estimate ha hA hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
