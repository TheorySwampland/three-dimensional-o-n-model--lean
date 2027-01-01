module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Compose

/-! The two continuous inputs of the reader as a smooth map of
profile parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}

open Interpolate (Controlled)
open Source.Expansion (Series)

variable {n : ℕ} {x y c : Point 2} {L H : ℝ}

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ}

variable {Ω₀ : E → Point 2 → ℝ} {q : E → Point 2 → ℝ}
    {r : E} {hν : IsFreeBoundaryState betaChi F.ν}



def flux (F : Frame) (t : ℝ) := gain F.ν F.t (exp t)
def gap (F : Frame) (a o t : ℝ) := a⁻¹ * (codim F.ν (F.t + t) - codim F.ν (F.t + o))

theorem flux_smooth (hν : IsFreeBoundaryState betaChi F.ν) : ContDiff ℝ ∞ (flux F) :=
  contDiff_iff_contDiffAt.mpr fun t =>
    (Equator.Quiet.Profile.gain_smooth hν F.t (exp_pos t)).comp t contDiff_exp.contDiffAt

theorem gap_smooth (hν : IsFreeBoundaryState betaChi F.ν) (a o : ℝ) :
    ContDiff ℝ ∞ (gap F a o) :=
  contDiff_const.mul (((Variation.optical_smooth hν).comp (contDiff_const.add contDiff_id)).sub
    contDiff_const)

def arrow (hν : IsFreeBoundaryState betaChi F.ν) (w : Window) (a : ℝ) (hq : Family q)
    (r : E) (t : E) : State w :=
  (⟨fun y => flux F (q t y.val),(flux_smooth hν).continuous.comp
    ((hq.spatial t).comp continuous_subtypeVal)⟩,
    ⟨fun y => gap F a (q r y.val) (q t y.val),
      continuous_const.mul (((Variation.optical_smooth hν).continuous.comp
        (continuous_const.add ((hq.spatial t).comp continuous_subtypeVal))).sub
        ((Variation.optical_smooth hν).continuous.comp
          (continuous_const.add ((hq.spatial r).comp continuous_subtypeVal))))⟩)

theorem arrow_smooth (hν : IsFreeBoundaryState betaChi F.ν) (w : Window) (a : ℝ)
    (hq : Family q) (r : E) : ContDiff ℝ ∞ (arrow hν w a hq r) := by
  let K := Metric.closedBall (0 : Point 2) (extent w)
  let Z := (⟨fun y : Disc w => codim F.ν (F.t + q r y.val),
    (Variation.optical_smooth hν).continuous.comp
      (continuous_const.add ((hq.spatial r).comp continuous_subtypeVal))⟩ : C(Disc w,ℝ))
  have hh := ((Family.constant (E := E) (continuous_const (y := F.t))).add hq).map
    (Variation.optical_smooth hν)
  exact ((hq.map (flux_smooth hν)).restrict K).prodMk
    ((contDiff_const (c := a⁻¹)).smul ((hh.restrict K).sub (contDiff_const (c := Z))))

theorem arrow_start (hν : IsFreeBoundaryState betaChi F.ν) (w : Window) (a : ℝ)
    (hq : Family q) (r : E) :
    arrow hν w a hq r r = start F w (q r) (hq.spatial r) hν := by
  refine Prod.ext ?_ ?_
  · rfl
  exact ContinuousMap.ext fun y => by simp [arrow,gap,start]

theorem proj_first (hν : IsFreeBoundaryState betaChi F.ν) (a : ℝ) (hq : Family q)
    (r : E) (v : Fin n → E) (y : Disc w) :
    (iteratedFDeriv ℝ n (arrow hν w a hq r) r v).1 y =
      iteratedFDeriv ℝ n (flux F ∘ fun t => q t y.val) r v := by
  let P := (ContinuousMap.evalCLM ℝ (M := ℝ) y).comp
    (ContinuousLinearMap.fst ℝ C(Disc w,ℝ) C(Disc w,ℝ))
  exact (congrArg (fun H => H v)
    (P.iteratedFDeriv_comp_left (arrow_smooth hν w a hq r).contDiffAt
      (i := n) (by simp))).symm

theorem proj_second (hν : IsFreeBoundaryState betaChi F.ν) (a : ℝ) (hq : Family q)
    (r : E) (v : Fin n → E) (y : Disc w) :
    (iteratedFDeriv ℝ n (arrow hν w a hq r) r v).2 y =
      iteratedFDeriv ℝ n (gap F a (q r y.val) ∘ fun t => q t y.val) r v := by
  let P := (ContinuousMap.evalCLM ℝ (M := ℝ) y).comp
    (ContinuousLinearMap.snd ℝ C(Disc w,ℝ) C(Disc w,ℝ))
  exact (congrArg (fun H => H v)
    (P.iteratedFDeriv_comp_left (arrow_smooth hν w a hq r).contDiffAt
      (i := n) (by simp))).symm

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
