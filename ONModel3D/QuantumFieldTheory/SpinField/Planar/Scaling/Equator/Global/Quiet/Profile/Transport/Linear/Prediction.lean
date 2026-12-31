module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Linear.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The free prediction of a sensor derivative minus the
smoothed linear tensor response is a positive mesh power. -/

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

open Selection.Observation.Estimate.Discrete.Change
open Equator.Trace.Source.Local.Report
open Mesh.Root (Nets)
variable {β P c C ρ : ℝ}

theorem residual_sub (z : Spacing → Spacing) (n : ℕ) (h : ℝ)
    (x : Point 2) (i : Fin 3) (d : Fin 2) (R : Finset Site) (F G : Site → Observable) :
    residual z n h x i d R G = residual z n h x i d R F +
      Score.assemble n (restrict R (F-G)) * signal z (mesh n) h x d := by
  have he : restrict R (F-G) = restrict R F - restrict R G := by
    funext a
    by_cases ha : a ∈ R <;> simp [restrict,ha]
  rw [he,Score.assemble_sub,sub_mul,residual,residual]
  abel

theorem linear_prediction (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform 1 ν W k D β P)
    (hc₀ : 0 < c) (hC₀ : 0 < C) (hρ : 1 < A*ρ) (hv : ReverseMoment ν ρ c C)
    (hK : 0 < K) :
    ∃ ε > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let g := reportScale α κ
      let h := g n
      let M := depth A h
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let Y := reading (Grid.Net.reading W ν (Grid.heights k D) k) g A n
      ∀ {r : ℕ} {B : Stokes.Potential} {R : Finset Site} {x : Point 2} {i : Fin 3},
        16*n ≤ r → Supported B 2 →
        Region B (fun _ : Fin 1 => x) (fun _ => Pi.single i 1) n (h*M) R →
        R ⊆ box (3*n) → (∀ a ∈ R, (n:ℝ)/2 ≤ ‖a‖) → ‖x‖ ≤ 1/16384 →
        (∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (B i j) y‖ ≤ K) →
        ∀ d : Fin 2, prediction (residual z n h x i d R (array n Y (Linear.strain n B))) r ≤
          L * h^ε := by
  let H := Grid.heights k D
  have h₀ := (zero_lt_one.trans hA).le
  obtain ⟨ε,hε,E,hE,he⟩ := expansion hν W H hk hp h₀ hK
  obtain ⟨J,hJ,hj⟩ := marked_price hν hp
  refine ⟨min 1 ε,lt_min one_pos hε,2+J*E,by positivity,?_⟩
  filter_upwards [full_prediction hν W hk hc hr hp hA hsize hβ hP hu hc₀ hC₀ hρ hv hK,
    room,he,hj,scales hp h₀] with n hf hroom he' hj' s g h M z Y r B R x i hw ho hg hR hl hx ha d
  let F := Stokes.full ν W H k n h M B
  let G := array n Y (Linear.strain n B)
  let Z := signal z (mesh n) h x d
  have hh : 0 < h := s.spacing
  have hle : h ≤ 1 := reportScale_le_one ..
  have hb : IsBoundedObservable Z := .of_continuous (continuous_signal ..)
  have hb' : IsBoundedObservable (residual z n h x i d R F) :=
    (IsBoundedObservable.of_continuous (continuous_moving ..)).sub
      ((Score.assemble_bounded (bounded_restrict R
        (fun a => (Score.full_local hν W H hk s hK ha a).1)) n).mul hb)
  have he'' : Fee n (F-G) (E * h^ε) := he' ha
  have ha' := hj' he'' (by positivity) hw (hroom.annulus hR hl) hx d
  rw [residual_sub z n h x i d R F G,add_mul]
  refine (prediction_add_le hb' ((he''.assemble R).mul hb) r).trans
    (add_le_add ((hf hw ho hg hR (by linarith) ha d).trans ?_) (ha'.trans ?_))
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh hle (min_le_left 1 ε)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh hle (min_le_right _ _)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
