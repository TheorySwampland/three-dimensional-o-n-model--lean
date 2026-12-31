module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Surface

/-! The physical inversion of a smooth magnetic word is computed on
its tests, without any ordering condition on the transformed times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Critical MeasureTheory Filter NonGaussian
open Axis.Purity.Insert (Grid Column)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le origin)
open Planar.Recovery.Plane (Realization space project common)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation translation_vacuum)
open Thermal.Dose.Transport.Physical (inverse inverse_apply inversion scaling)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open Equator.Quiet.Level.Disk (physical_radius scale_one scale_keeps kelvinChange kelvin_pairs)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (X : Column g)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "J" => j c hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends
local notation "V" => inverse (inversion d.speed) Θ (scaling d.speed) 0
local notation "R" => travel (translation hν hW g.tends)
local notation "hm₀" => common hν g.raw g.vanishing g.limit hn


open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open Axis.Purity.Insert.Vacuum (packet packet_ae)
open UniqueCFT.Kelvin (Good)
open Radial.Element (Admissible)
open Selection.Letter.Packet.Field.Plane.Vertex (inversion_upper)

variable {m : ℕ} {f : Fin m → RealTest}

theorem good (hf : Admissible f) (i : Fin m) : Good (f i) :=
  ⟨hf.compact i,fun h => lt_irrefl (0:ℝ) (hf.future i 0 h)⟩

theorem admissible (Δ : ℝ) (hf : Admissible f) : Admissible (kelvin Δ ∘ f) := by
  have h := kelvin_acts Δ
  refine ⟨fun i => (h.good (good hf i)).1,?_,?_⟩
  · intro i x hx
    obtain ⟨y,hy,rfl⟩ := h.support (good hf i) hx
    exact inversion_upper (hf.future i y hy)
  intro i k hik
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨y,hy,rfl⟩ := h.support (good hf i) hx
  obtain ⟨z,hz,he⟩ := h.support (good hf k) hx'
  have hzy : z = y := (show Function.Involutive UniqueCFT.Kelvin.inv from
    UniqueCFT.Kelvin.inv_inv).injective he
  exact Set.disjoint_left.mp (hf.separate hik) hy (hzy ▸ hz)

include X in
theorem physical (x : space g.Q) :
    V (J x) = J ((kelvinChange X.system.covariance hm₀).act x) := by
  have h := physical_radius c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale
    g.probe X.scales X.system.covariance d.kinematics d.disks d.rays one_pos x
  have he : (scale_keeps X.scales one_pos).symm.act x = x := by
    rw [← scale_one X.scales ((scale_keeps X.scales one_pos).symm.act x),
      Equator.Quiet.Level.Keeps.act_symm]
  rw [Equator.Quiet.Level.Corner.mirror_radius d.space d.speed one_pos,Real.log_one,mul_zero,
    (scaling d.speed).zero,Equator.Quiet.Level.Disk.Path.atRadius_apply,scale_one X.scales,he] at h
  rw [inverse_apply,mul_zero,(scaling d.speed).zero]
  exact h

theorem sample (l : Fin m → Fin 2) (hf : Admissible f) :
    V (J (project g.Q (packet g l f))) =
      J (project g.Q (packet g l (kelvin X.Δ ∘ f))) := by
  rw [physical g c hn hW d X]
  have h := kelvin_pairs X.system.covariance hm₀ l f (good hf)
    (fun x => ((∏ i, x i : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (Finset.measurable_prod _ fun i _ => measurable_pi_apply i))
  exact congrArg J (h.congr (packet_ae g l f).symm (packet_ae g l (kelvin X.Δ ∘ f)).symm).project

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
