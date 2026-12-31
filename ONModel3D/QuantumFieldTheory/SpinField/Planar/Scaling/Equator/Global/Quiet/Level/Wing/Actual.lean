module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import UniqueCFT.Conformal.WordVacuum

/-! Uniform two-circle prices on the actual physical source. The
terminal pressure estimate now uses no additional assumption about
the chamber sweeps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Real
open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem actual : OnSource hν hS hp P Ready := by
  intro hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY
  have hi := Strong.integrated hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hh := Pivot.actual hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hg := Corner.circles hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hr := Disk.rotations hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hℓ := Disk.Rotation.line hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact ready q hg (fun _ => UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..))
    hr hℓ hh hi

theorem coarse : OnSource hν hS hp P Coarse := by
  intro hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact (actual hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY).coarse

def Terminal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) :=
  ∀ᶠ T : ℝ in atTop, ∃ D : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ u ∈ Ioc 0 (h ^ (9/8 : ℝ)), ∀ᶠ d in 𝓝[>] (0:ℝ),
      Tip.Allow (Tip.terminal (ξ T) (planeNet G.net) h d u)
        (d*(D*(h^(1/8:ℝ)*log (exp 1/h))))

theorem terminal_of_ready {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {G : Ground H}
    {ξ : ℝ → H} {F : ℝ → ℝ} {Δ : ℝ} (h : Ready G ξ F Δ) : Terminal G ξ F Δ := by
  obtain ⟨l,t,w,l₀,δ,C,hl,ht,hw,_,he⟩ := h
  filter_upwards [he (1/2) ⟨by norm_num,by norm_num⟩] with T hT
  let m := T^(1/(3-Δ))
  let d := C*(m*m^(-(1/2:ℝ)))^36
  have hs : Setting G ξ T d ∧ Strong.Hinge.Priced (ξ T) (planeNet G.net) l₀ δ d := hT
  obtain ⟨_,_,⟨q⟩⟩ := hs.1.source
  refine ⟨13107200*(10^92*d)/l,Tip.terminal_rate ⟨q.planar,q.circles⟩ hs.1.circles q.unit
    hs.1.rotations hs.1.vacuum hl (mul_nonneg (by norm_num) hs.1.pos) ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hw.small.1)] with r hr hr'
  exact total hs.1 hs.2 hl ht (hw.shrink ⟨hr,le_of_lt hr'⟩)

theorem terminal : OnSource hν hS hp P Terminal := by
  intro hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact terminal_of_ready (actual hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
