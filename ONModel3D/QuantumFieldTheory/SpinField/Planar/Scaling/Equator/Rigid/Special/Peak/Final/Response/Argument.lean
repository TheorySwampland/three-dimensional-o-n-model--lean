module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Order

/-! Let the logarithmic source vary in a Banach parameter which
includes an arbitrary bounded continuous perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile (amp codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff BoundedContinuousFunction

namespace Response

open Selection.Network.Table (Label)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame} {X Y : E → Observable}

open Equator.Quiet.Profile.Insertion (cut_smooth)
open scoped Classical

variable {f g : E → Point 2 → ℝ}

abbrev Signal := Point 2 →ᵇ ℝ
abbrev Input := Point 2 × Signal

def restriction (K : Set (Point 2)) [CompactSpace K] : Signal →L[ℝ] C(K,ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun b => ⟨fun y => b y.val,b.continuous.comp continuous_subtypeVal⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun b => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg b)).mpr fun y =>
        b.norm_coe_le_norm y.val

theorem bounded : Family (fun b : Signal => ⇑b) :=
  ⟨fun b => b.continuous,fun y =>
    (BoundedContinuousFunction.evalCLM ℝ (β := ℝ) y).contDiff,
    fun K _ => (restriction K).contDiff⟩

def argument (ω₀ : Point 2 → Point 2 → ℝ) (x : Input) := ω₀ x.1 + ⇑x.2

theorem family {ω₀ : Point 2 → Point 2 → ℝ} (h : ContDiff ℝ ∞ (Function.uncurry ω₀)) :
    Family (argument ω₀) :=
  ((Family.joint h).pre contDiff_fst).add (bounded.pre contDiff_snd)

variable {W : Point 2 → ℝ}

theorem source (hν : IsFreeBoundaryState betaChi F.ν) (hW : Continuous W) (h : Family f) :
    Family (fun e => F.source W (f e)) := by
  have hh : ContDiff ℝ ∞ (fun t => gain F.ν F.t (Real.exp t)) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      (Equator.Quiet.Profile.gain_smooth hν F.t (Real.exp_pos t)).comp t
        Real.contDiff_exp.contDiffAt
  exact (Family.constant hW).mul (h.map hh)

theorem weighted (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hW : Continuous W) (hk : HasCompactSupport W) (h : Family f) :
    Smooth (fun e => F.weight (F.source W (f e))) :=
  ((source hν hW h).field hρ hk fun e y hy => by
    rw [Frame.source,image_eq_zero_of_notMem_tsupport hy,zero_mul]).exp

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
