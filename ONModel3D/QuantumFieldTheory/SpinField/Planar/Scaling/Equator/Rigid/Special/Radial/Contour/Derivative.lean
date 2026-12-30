module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Bridge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Heated
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Antiunitary
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Tactic.FunProp

/-! Differentiation of the moving label on the full Hilbert space.
Pointwise differentiability and uniform boundedness give a continuous
linear derivative on labels at each fixed time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour

open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical
open Real (log exp)
open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {a s t u b : ℝ}

variable {U : ℝ → Motion H}

private theorem varying (hc : Clock U p) {f : ℝ → ℝ} {z : ℝ → H}
    (hf : DifferentiableAt ℝ f t) (hp : 0 < f t) (hz : DifferentiableAt ℝ z t) :
    DifferentiableAt ℝ (fun s => p (f s) (z s)) t := by
  have hd (x : H) : DifferentiableAt ℝ (fun s => p (f s) x) t :=
    (Passage.heat_derivative hc hp x).differentiableAt.comp t hf
  have hb : ∀ᶠ s in 𝓝 t, ‖p (f s)‖ ≤ 1 :=
    (hf.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ h => hc.contract _ h.le
  exact (product (A := fun s => p (f s)) hb (hd (z t)).hasDerivAt
    (hd _).continuousAt hz.hasDerivAt).differentiableAt

private theorem reflect {z : ℝ → H} (J : Conjugation H) (hz : DifferentiableAt ℝ z t) :
    DifferentiableAt ℝ (fun s => J.act (z s)) t :=
  (real J).differentiableAt.comp t hz

theorem wave_differentiable (h : Heats J l p) (hc : Clock U p)
    (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) (x : H) :
    DifferentiableAt ℝ (wave J l p a x) t := by
  obtain ⟨r,hr⟩ := fits ht
  let L := (l (log (r^2*a/4))).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ := hr.second
  have h₂ := hr.radius
  have hl : DifferentiableAt ℝ (lower a r) t :=
    by unfold lower; fun_prop (disch := exact h₁.ne')
  have hm : DifferentiableAt ℝ (middle a r) t := by unfold middle; fun_prop
  have hu : DifferentiableAt ℝ (upper r) t :=
    by unfold upper; fun_prop (disch := exact (mul_pos h₂ h₁).ne')
  have hv : DifferentiableAt ℝ (fun s => L (p (upper r s) x)) t :=
    (L.restrictScalars ℝ).differentiableAt.comp t
      (varying hc hu hr.upper_pos (differentiableAt_const x))
  have hy := varying hc hl (hr.lower_pos ha)
    (reflect J (varying hc hm (hr.middle_pos ha) (reflect J hv)))
  exact hy.congr_of_eventuallyEq (hr.nearby.mono fun _ h' => factor h ha h' x)

def waveMap (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (a t : ℝ) : H →L[ℂ] H :=
  (p (front a t-a/4)).comp ((shifted l (log (scale a t))).comp (J.push (p (last t))))

theorem waveMap_apply (t : ℝ) (x : H) :
    waveMap J l p a t x = wave J l p a x t := rfl

/-- The linear response to a change of conformal parameter. -/
theorem wave_speed [CompleteSpace H] (h : Heats J l p) (hc : Clock U p)
    (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ B : H →L[ℂ] H, ∀ x, HasDerivAt (wave J l p a x) (B x) t := by
  let v (x : H) := deriv (wave J l p a x) t
  have hv (x : H) : HasDerivAt (wave J l p a x) (v x) t :=
    (wave_differentiable h hc ha ht x).hasDerivAt
  obtain ⟨r,hr⟩ := exists_seq_tendsto (𝓝[≠] t)
  let A (n : ℕ) := (r n-t)⁻¹ • (waveMap J l p a (r n) - waveMap J l p a t)
  have hl (x : H) : Tendsto (fun n => A n x) atTop (𝓝 (v x)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp (hv x) |>.comp hr).congr fun n => ?_
    simp only [Function.comp_apply,A,slope_def_module,_root_.smul_apply,
      _root_.sub_apply,waveMap_apply]
  obtain ⟨C,hC⟩ := banach_steinhaus (g := A) fun x => by
    obtain ⟨M,hM⟩ := (hl x).norm.bddAbove_range
    exact ⟨M,fun n => hM (mem_range_self n)⟩
  let D : H →ₗ[ℂ] H :=
    { toFun := v
      map_add' := fun x y => tendsto_nhds_unique (hl (x+y))
        (((hl x).add (hl y)).congr fun n => (map_add (A n) x y).symm)
      map_smul' := fun c x => tendsto_nhds_unique (hl (c • x))
        (((hl x).const_smul c).congr fun n => (map_smul (A n) c x).symm) }
  have hD (x : H) : ‖D x‖ ≤ C*‖x‖ :=
    le_of_tendsto (hl x).norm (.of_forall fun n => (A n).le_of_opNorm_le (hC n) x)
  exact ⟨D.mkContinuous C hD,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour
end
