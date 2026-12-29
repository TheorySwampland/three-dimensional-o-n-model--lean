module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Minimum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Weak
import Mathlib.Tactic.Linarith

/-! Compare the two depths using the same sample of the field.
Both magnetic normalizations may depend on the lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference Critical MeasureTheory Filter QFTInfra.Foundation
open Meet.Restart (Regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {A : Type} [Fintype A] {m : ℕ} {U V : Reader A}

theorem origin (U : Reader A) (ω : Field 2) : U.sensor.read ω 0 = U.law ω := by
  change U.law (ω.comp (Reference.translate 0)) = U.law ω
  apply congrArg U.law
  apply ContinuousLinearMap.ext
  intro f
  change ω (Reference.translate 0 f) = ω f
  refine congrArg ω (SchwartzMap.ext fun x => ?_)
  simp [Reference.translate,SchwartzMap.compSubConstCLM_apply]
  exact congrArg f (sub_zero x)

theorem regular_step (Δ : ℝ) (K : Channel (width m) A) (hu : Regular U) :
    Regular (Sensor.step Δ K U) := by
  have hd : Continuous (Sensor.D Δ m) :=
    (continuous_const_smul _).comp ((Dilation.pull (Recovery.Letter.Restart.wide m)).precomp ℝ).continuous
  intro a
  refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ continuous_const
  exact continuous_finsetProd _ fun i _ => (hu.read i.val (x i)).comp hd

theorem regular_iterate (Δ : ℝ) (K : Channel (width m) A) (hu : Regular U) (n : ℕ) :
    Regular ((Sensor.step Δ K)^[n] U) := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact regular_step Δ K ih

variable {ι Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}
    {μ : FieldLaw 2} {l : Filter ι} [l.NeBot] {s : ι → Ω → Field 2}
    {u v : ι → ℝ} {B : ℝ}

theorem compare (hu : Regular U) (hv : Regular V) (a : A)
    (hs : ∀ i, Measurable (s i))
    (hm : Tendsto (fun i => ν.map (s i)) l (𝓝 μ))
    (h₁ : Tendsto u l (𝓝 1)) (h₂ : Tendsto v l (𝓝 1))
    (hb : ∀ ε > (0:ℝ), ∀ᶠ i in l,
      (∫ x, |(U.law (u i • s i x)).mass a - (V.law (v i • s i x)).mass a| ∂ν.toMeasure)
        ≤ B + ε) :
    (∫ ω, |(U.law ω).mass a - (V.law ω).mass a| ∂μ.toMeasure) ≤ B := by
  let f (ω : Field 2) (p : ℝ × ℝ) :=
    |(U.law (p.1 • ω)).mass a - (V.law (p.2 • ω)).mass a|
  have hc : Continuous (Function.uncurry f) :=
    (((hu a).comp ((continuous_fst.comp continuous_snd).smul continuous_fst)).sub
      ((hv a).comp ((continuous_snd.comp continuous_snd).smul continuous_fst))).abs
  have hf (ω p) : ‖f ω p‖ ≤ 1 := by
    unfold f
    rw [Real.norm_eq_abs,abs_abs]
    obtain ⟨h,h'⟩ := And.intro ((U.law (p.1 • ω)).positive a) ((V.law (p.2 • ω)).positive a)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ h'.le).trans ((U.law _).le_one _),
      (sub_le_self _ h.le).trans ((V.law _).le_one _)⟩
  have ht : Tendsto (fun i => (u i,v i)) l (𝓝 (1,1)) := h₁.prodMk_nhds h₂
  have he : (∫ ω, f ω (1,1) ∂μ.toMeasure) ≤ B := by
    refine minimum hm ht hc hf fun ε hε => ?_
    filter_upwards [hb ε hε] with i hi
    have h : Continuous (fun ω => f ω (u i,v i)) := hc.comp (continuous_id.prodMk continuous_const)
    rw [ProbabilityMeasure.toMeasure_map,integral_map (hs i).aemeasurable h.aestronglyMeasurable]
    exact hi
  simpa only [f,one_smul] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
