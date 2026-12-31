module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Rank.Whole

/-! The calibrated magnetic form forces a nonzero low projection at the base. Strong convergence then carries this positive norm to all nearby laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Low (layer)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Network.Flow
open Network.Eliminate (low)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {ψ : RealTest} {p D : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ} {P : I → FieldLaw 2}

theorem moment (s : Data Q K Δ) (ψ : RealTest) (n : ℕ) :
    Integrable (fun ω => (ω (componentTest (N := 2) 0 ψ))^n) Q.toMeasure := by
  simpa only [Fin.prod_const] using s.products n (fun _ => componentTest (N := 2) 0 ψ)

theorem image_strong [l.IsCountablyGenerated] (u : Motion l P k δ Q K Δ)
    (hc : CompactBound l k δ) (h : (Sphere.magnetic ψ).localCell) :
    Strong l (fun i => image (k i) (δ i) h) (image K Δ h) := by
  have hi := u.near.mono fun _ h => h.conformal
  have hm : Strong l (fun i => (single h).vector (magneticExtension (k i)) (δ i))
      ((single h).vector (magneticExtension K) Δ) := by
    refine ⟨weak_word u.base.conformal hi hc u.pair _,fun {v v₀} hv => ?_⟩
    rw [real_inner_comm]
    exact (hv.window_pair u.base.conformal hi hc _).congr fun _ => real_inner_comm ..
  have ht : Tendsto (fun i => multiplier (δ i)) l (𝓝 (multiplier Δ)) :=
    tendsto_const_nhds.rpow (u.exponent.sub_const 3) (Or.inl Sphere.quarter.property.ne')
  exact hm.smul ht

def ReferenceLower (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) : Prop :=
  ∃ a > (0:ℝ), ∀ t : Spacing, t.val ≤ 1 →
    a * t.val^(2*Δ) ≤ Sphere.form Q Δ t
      ((Sphere.magnetic ψ).anchor Δ) ((Sphere.magnetic ψ).anchor Δ)

def size (K : Kernel 2) (Δ p : ℝ) (h : (Sphere.magnetic ψ).localCell) : ℝ :=
  ‖Rank.whole K Δ p (image K Δ h)‖

theorem size_pos (s : Data Q K Δ) (hg : Reference.Generates G Q)
    (hψ : Pack.Probe Q ψ) (hr : ReferenceLower Q Δ ψ)
    [FiniteDimensional ℝ (layer K Δ p)] (hΔ : 0 < Δ) (hp : Δ < p) :
    0 < size K Δ p (Sphere.magnetic_cell hψ) := by
  let h := Sphere.magnetic_cell hψ
  have hm : (Sphere.magnetic ψ).square Q := moment s ψ 2
  unfold size
  rw [Rank.whole_eq inferInstance,← anchored_image s hg h hm]
  apply norm_pos_iff.mpr
  intro hz
  have hu := (layer K Δ p).starProjection_apply_eq_zero_iff.mp hz
  obtain ⟨a,ha,he⟩ := hr
  have h₀ : 0 < 2*p-2*Δ := by linarith only [hp]
  have ht := ((Real.continuous_rpow_const h₀.le).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  rw [Real.zero_rpow h₀.ne'] at ht
  obtain ⟨t,h₁,h₂⟩ := (Stress.Fusion.Odd.Layer.eventually_unit.and
    (ht.eventually (gt_mem_nhds ha))).exists
  let r : Spacing := ⟨t,h₁.1⟩
  have hd := (he r h₁.2).trans
    (anchored_decay s hg h hm (hΔ.trans hp).le hu h₁.2)
  rw [Sphere.magnetic_pair hψ,mul_one] at hd
  rw [Real.rpow_sub h₁.1,div_lt_iff₀ (Real.rpow_pos_of_pos h₁.1 _)] at h₂
  exact h₂.not_ge hd

theorem size_limit [l.IsCountablyGenerated] (u : Motion l P k δ Q K Δ)
    (hc : CompactBound l k δ) (h : (Sphere.magnetic ψ).localCell)
    [FiniteDimensional ℝ (layer K Δ p)]
    (hp : 0 ≤ p) (hd : Δ < p) (hD : p < D)
    (he : layer K Δ p = layer K Δ Δ) (he' : layer K Δ D = layer K Δ p)
    (hf : ∀ᶠ i in l, FiniteDimensional ℝ (layer (k i) (δ i) p)) :
    Tendsto (fun i => size (k i) (δ i) p h) l (𝓝 (size K Δ p h)) := by
  have ht : CutsAt l p (fun i => Rank.whole (k i) (δ i) p) :=
    hf.mono fun _ hi => ⟨hi,Rank.whole_eq hi⟩
  unfold size
  rw [Rank.whole_eq inferInstance]
  exact ((image_strong u hc h).project u hd hD he he' hp ht).norm

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
