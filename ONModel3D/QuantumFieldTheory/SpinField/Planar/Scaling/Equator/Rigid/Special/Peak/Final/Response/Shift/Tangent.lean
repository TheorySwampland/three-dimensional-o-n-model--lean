module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Shift.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Price

/-! Differentiation through the change of the second aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}

variable {V : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}


open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource Pricing)
open Source.Tail (Mixture Patch)
open Moment.Trial (SourceData)
open Source.Expansion (compact affine)

variable {d : State w} {H : ℝ}

open Moment.Trial (Length Resources)
open Moment.Endpoint (Mode Active Bound)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Interpolate (Controlled)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {J : Site → ℝ}
  {p l R Z V q₀ M₀ E₀ : ℝ} {i : Fin 3} {e : Mode}

open Moment.Offset (widen)
namespace Shift

variable {J₁ : Site → ℝ} {b : State w} {σ : ℝ}

variable {Ω₀ : E → Point 2 → ℝ}


theorem physical (hν : IsFreeBoundaryState betaChi F.ν) (h : ContDiff ℝ ∞ (Function.uncurry Ω₀))
    (g : Response.Signal) (ha : 0 < a) (hf : 0 < w.f) (he : w.f ≤ w.L)
    (r : E × ℝ) (J : Site → ℝ) (i : Fin 3) (v : ℝ) :
    pure F (widen w v) Ω₀ g J i - pure F w Ω₀ g J i =
      a^2 • (difference F w a (path Ω₀ g r) J i v ∘
        arrow hν w a (path_family h g) r) := by
  rw [identify (w := widen w v) hν h g ha hf he r,identify hν h g ha hf he r,← smul_sub]
  rfl

theorem applied {H W : E × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hW : ContDiff ℝ ∞ W)
    (r : E) (V : Fin n → E) :
    iteratedFDeriv ℝ n (tangent H) r V - iteratedFDeriv ℝ n (tangent W) r V =
      iteratedFDeriv ℝ (n+1) (H-W) (r,0) (directions V) := by
  rw [derivative H hH,derivative W hW,
    iteratedFDeriv_sub (hH.of_le (by simp)) (hW.of_le (by simp)),Pi.sub_apply,_root_.sub_apply]

end Shift
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
