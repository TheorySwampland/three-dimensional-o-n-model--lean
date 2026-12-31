module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Linear.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Linear.Correction
import Mathlib.Tactic.Ring

/-! The full nonlinear response differs from the smoothed
linear tensor by an array whose short-wall price vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open MeasureTheory QFTInfra.Foundation Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Response.Support (patch mem_patch)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : Grid.Law} {n : ℕ} {h : ℝ} {x : Point 2}
open Rigid.Special.WallFilter
open Response.Root (Scale)
open Selection.Network.Eliminate.Origin.Cap.Law
variable {A α κ K D : ℝ} {k r : ℕ} {R : Finset Site}
    {F G : Site → Observable}

open Selection.Observation.Estimate.Discrete (Raw)
open Stokes (correctionArray linearArray)

theorem sample_array (W : Grid.Window) (H : Grid.Marks) (B : Stokes.Potential)
    (g : ℕ → ℝ) :
    array n (Mesh.sample (Grid.Net.reading W ν H k) g A n) (Linear.strain n B) =
      linearArray ν W H k A B (g n) n := by
  funext a σ
  rw [linearArray,Mesh.physical,contraction_smul_right]
  rfl

theorem expansion (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) (hK : 0 < K) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let g := reportScale α κ
      let Y := Selection.Observation.Estimate.Discrete.Change.reading (Grid.Net.reading W ν H k) g A n
      ∀ {B : Stokes.Potential},
        (∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (B i j) y‖ ≤ K) →
        Fee n (Stokes.full ν W H k n (g n) (depth A (g n)) B -
          array n Y (Linear.strain n B)) (C * (g n)^ε) := by
  obtain ⟨ε,hε,C,hC,hc⟩ := corrections hν W H hk hp hA (by positivity : 0 < 6*K)
  obtain ⟨D,hD,hd⟩ := smooth_error hν W H hk hp hA
  let P := 2048^3 * (9*D*(6*K))
  have hP : 0 < P := by unfold P; positivity
  refine ⟨min ε (1/2),lt_min hε (by norm_num),C+P,by positivity,?_⟩
  filter_upwards [hc,hd,room,scales hp hA] with n h₁ h₂ hr s g Y B ha
  let U := Mesh.sample (Grid.Net.reading W ν H k) g A n
  let T := Linear.strain n B
  let F := Stokes.full ν W H k n (g n) (depth A (g n)) B
  let Z := correctionArray ν W H k A B Flux.quadratic (g n) n +
    correctionArray ν W H k A B Flux.remainder (g n) n
  have hh : 0 < g n := s.spacing
  have hu : g n ≤ 1 := reportScale_le_one ..
  have hreg := Stokes.regular B hK (fun i j => ha i j 3 (by decide))
    (fun i j => ha i j 4 le_rfl)
  have he : F = array n U T + Z := by
    unfold U T
    rw [sample_array]
    exact funext fun a => (Stokes.full_expansion s hν W H hk hreg a).trans (add_assoc ..)
  have he' : F - array n Y T = Z + array n (U-Y) T := by
    rw [array_sub,he,add_comm (array n U T),add_sub_assoc]
  have hq := array_fee (T := T) hr (by positivity : 0 ≤ D * g n^(1/2:ℝ)) h₂
    (by positivity : 0 ≤ 6*K) (fun a => Stokes.strain_bound B _ (fun i j => ha i j 2 (by decide) _))
  rw [he']
  refine ((h₁ hreg).add hq).mono ?_
  rw [add_mul,show 2048^3 * (9*(D*g n^(1/2:ℝ))*(6*K)) = P * g n^(1/2:ℝ) by unfold P; ring]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hu (min_le_left _ _)) hC.le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hu (min_le_right _ _)) hP.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
