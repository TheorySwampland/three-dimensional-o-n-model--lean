module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The unexpanded cell sum tests small against all continuous functions
of a distant wall on the same physical grid. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Mesh.Root (Nets)
open Response.Annulus (charge)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell (Panel Equipped)
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P K : ℝ} {k n : ℕ}

private theorem active {B : Stokes.Potential} {h : ℝ} (hs : Response.Root.Scale n A h)
    (ho : Supported B 2) :
    Region B (0 : Fin 0 → Point 2) 0 n (h*depth A h) (box (3*n)) := by
  refine ⟨fun i => Fin.elim0 i,fun _ _ i => Fin.elim0 i,?_⟩
  intro a ha
  have hn := hs.positive
  have hx : 3 < ‖Stress.position (mesh n) a‖ := by
    rw [mem_box_norm,Nat.cast_mul,Nat.cast_ofNat] at ha
    change 3 < ‖(mesh n).val • Grid.embed a‖
    rw [norm_smul,mesh_val hn,Real.norm_of_nonneg (by positivity),Grid.norm_embed,
      ← div_eq_inv_mul,lt_div_iff₀ (by positivity)]
    exact lt_of_not_ge ha
  refine ⟨0,fun p hp => ?_⟩
  have hpos : 2 < ‖p‖ := by
    rw [norm_sub_rev] at hp
    linarith only [hs.small,hx,hp,norm_le_norm_sub_add (Stress.position (mesh n) a) p]
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
  exact ho.velocity hy

private theorem comparison (hP : 0 < P) (hβ : 0 < β) :
    ∀ᶠ M : ℝ in atTop, ∀ {N : Nets} {b : Bool} {W : Grid.Window} {z : Spacing → Spacing}
      {n L r : ℕ} {h A D K : ℝ} {B : Stokes.Potential} {X : Observable},
      M = depth A h → Response.Root.Scale n A h → 16*n ≤ r →
      N.length b = n*h → N.Comparable →
      Rigid.More.Estimated 0 N b ν W M (charge P β M) →
      Equipped ν W z N.k 0 n h M 3 D L → Supported B 2 →
      0 < K → (∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (B i j) y‖ ≤ K) →
      WallTest r X → Continuous X →
      |pairing N ν W n h M B (box (3*n)) X| ≤ price W N.k 3 h K β M := by
  filter_upwards [panel_mean P hβ] with M hm N b W z n L r h A D K B X hM hs hr hℓ hc he hq ho hK ha hx ht
  subst M
  let M := depth A h
  have hν := hq.setting.schedule.control.free
  have hv := Stokes.regular B hK (fun i j => ha i j 3 (by decide))
    (fun i j => ha i j 4 le_rfl)
  obtain ⟨hi,hval⟩ := External.record hs hν hℓ W hv (box (3*n)) ht
  rw [← hval]
  refine abs_integral_le_integral_abs.trans (Annulus.resample (b := b) hi.abs ?_)
  intro w hw hw'
  let s : Panel := ⟨N,b,w,ν,W,z,n,h,M,3,0,0,charge P β M⟩
  have hs' : s.Valid :=
    ⟨hν,hs.positive,hs.spacing,hℓ,hq.large,by
      change h * depth A h ≤ _
      linarith only [hs.small],hw,hc,hq.positive,fun i => Fin.elim0 i,
      (Annulus.charge_pos hP hs.depth β).le,he⟩
  have hu : s.Available D L := ⟨hs',hq.setting,hq.motion,hq.localBound,hq.scope⟩
  have hd : (3:ℝ) = ((3*n:ℕ):ℝ)/n := by
    have hn := hs.positive
    push_cast
    field_simp
  exact hm hq.size (by norm_num : (3:ℝ) ≤ 4) hr hu
    (hs'.domain hd (Finset.Subset.refl _) (active hs ho))
    (fun i j y hy => ho i j y (le_trans (by norm_num : (2:ℝ) ≤ 3) hy)) hK ha hx ht hw'

/-- Estimate before the single change from the state to the finite free cube. -/
theorem wall_motion (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform 0 ν W k D β P) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let M := depth A h
      ∀ {r : ℕ} {B : Stokes.Potential} {X : Observable}, 16*n ≤ r → Supported B 2 →
        (∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (B i j) y‖ ≤ K) → WallTest r X → Continuous X →
        |(mesh n).val ^ 3 * ∑ a ∈ box (3*n),
          ∫ σ, Stokes.full ν W (Grid.heights k D) k n h M B a
            (QFTInfra.Lattice.MaximalCorrelation.translate a σ) * X σ ∂ν.toMeasure| ≤ price W k 3 h K β M := by
  have h₀ := zero_lt_one.trans hA
  filter_upwards [Shell.equipped hν W hk hc hr hp hA hsize 0,Shell.supply hk hp h₀ hu,
    Response.Root.eventual_scale h₀.le (Shell.spacing hp) hp.length,
    (Nets.depth_tendsto hp h₀).eventually (comparison (ν := ν) hP hβ),
    (tendsto_inv_nhdsGT_zero.comp (Shell.spacing hp)).eventually_ge_atTop 3]
    with n hq hsup hs hm hd h M r B X hw ho ha hx ht
  obtain ⟨N,hk',hD',hℓ,hcomp,he⟩ := hsup
  have hq' := hq 3 (by norm_num) hd
  rw [← hk'] at hq'
  have hf := hm rfl hs hw hℓ hcomp he hq' ho hK ha hx ht
  unfold pairing at hf
  rwa [hk',hD'] at hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
