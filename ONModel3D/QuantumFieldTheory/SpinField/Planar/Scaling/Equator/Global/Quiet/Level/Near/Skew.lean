module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rate.Pressure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
import Mathlib.Tactic.Linarith

/-! The two narrow rim prices cancel at the required uniform
scale. Only the averaged full generator of the bridges remains
in the hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real
open Loop.Time
open Light.Plane (origin_norm nested_le)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j)
open Selection.Speed (spacing)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open scoped Topology

open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Source (strength)

def BridgeAverages {Q : FieldLaw 2} {Δ v : ℝ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ)
    (G : Ground H) (J : space Q →ₗᵢ[ℂ] H) (F : ℝ → ℝ) : Prop :=
  ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ T in atTop, ∀ r ∈ interval,
    let d := 3-Δ
    let s := width Δ T
    let U := strength (1/d) T r
    let K := fun c => skew hu G J U (bridge d c s)
    |K (cos r) + K (-cos r) - (charge F Δ T r + charge F Δ T (π-r) -
      2 * charge F Δ U (π/2))| ≤ e T

local notation "Ξ" => Planar.Recovery.Block.Coupling.Space

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

def OnBridge (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (Q : FieldLaw 2) : Prop :=
  ∀ (hQ : Q ∈ clusterLaws ν S p) (Δ : ℝ) (hd : Scales Q Δ), Conformal (Magnetic.kernel Q) Δ →
    ∀ (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
      (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q))
      (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
      (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
      (W : Ultrafilter (ℕ × ℕ)) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
      (ρ : Measure Ξ) (_ : IsProbabilityMeasure ρ) (x : ℕ → Ξ → SpinConfiguration 2) (X : Ξ → Field 2)
      (r : Realization ρ ν.toMeasure Q x X
        fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) ((spacing ∘ t) n)),
      let ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
      let he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
      let G := Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
      Kinematics G → DiskLaw G → Rays G →
        BridgeAverages (Sphere.calibrate hν hS hp hQ hd).2.1 G
          (j r hν hS ha hl hn hu (nested_le U hW) ht he) (Sphere.freeEnergy hν hS hp hQ hd)

theorem near_of_bridge (hb : OnBridge hν hS hp Q) : OnSource hν hS hp Q Level.Near := by
  apply near_of_both hν hS hp
  intro hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha he G K hD hY
  have hh := Sphere.calibrate hν hS hp hQ hd
  have hδ := prepare_dimension hν hS hp hQ hd
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨h₁,h₂,-,-⟩ := hg.calibrated hν hS hp hQ hd
  have hΔ : Δ ∈ Set.Ioo (1/2:ℝ) (3/4) :=
    ⟨by linarith only [h₁,hg.gap],by linarith only [h₂,hg.gap]⟩
  let J := j r hν hS ha hl hn hu (nested_le U hW) ht he
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht he K
  have hC := Corner.circles hν hS hp hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := (Rigid.Special.Interior.system hν hS hp hQ hd hc).covariance
  have hcov : Disk.Covers hd hf (Planar.Recovery.Plane.common hν hS ha hl hn) G J :=
    (Disk.physical_reflections r hν hS ha hl hn hu hW ht he hp hd hf K hD hY hC).covers
  have hΩ : J (Planar.Recovery.Plane.vacuum Q) = G.vacuum :=
    Planar.Recovery.Plane.Embedding.j_vacuum r hν hS ha hl hn hu (nested_le U hW) ht he
  have hΩ' : ‖G.vacuum‖ ≤ 1 := (origin_norm hν (nested_le U hW) (ht.mono_left hu)).le
  obtain ⟨_,_,hm,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  have hact : Fan.Acts (G.net.cut 0) J hm.1 (√(Rigid.line Q 1))⁻¹ := by
    intro ψ Y hY' hs
    exact RayReading.action r hν hS ha hl hn hu hW ht he hp hQ K hY' hs
  obtain ⟨e,he₁,hK⟩ := hb hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨f,hf₁,hR⟩ := Rate.uniform hν hS hp hQ hd hc hΔ
  refine ⟨fun T => max (e T) (f T),by simpa only [max_self] using he₁.max hf₁,?_⟩
  obtain ⟨κ,_,hk,_,hb'⟩ := Near.range (show Δ < 3 by linarith only [hΔ.2])
  filter_upwards [hK,hR] with T hT hR'
  intro θ hθ
  obtain ⟨hU,hs,hs',hfit,hsmall⟩ := hR' θ hθ
  let V := strength (1/(3-Δ)) T θ
  have hv := Polar.relative_disk hν hS hp hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY V
  have heq : cost hh.2.1 G J (fun z => V * Sphere.weight (3-Δ) z) =
      V * deriv (Sphere.free hh.2.1) V - Sphere.free hh.2.1 V := by
    rw [cost,spherical hν hS ha hl hn hh.2.1 hδ hh.2.2 hh.1 (zero_lt_one.trans_le hU)]
    exact hv.2
  refine ⟨(hT θ hθ).trans (le_max_left _ _),le_trans ?_ (le_max_right _ _)⟩
  rw [heq]
  exact (Rim.bound hν hS ha hl hn hp hQ hd hΩ hΩ'
    (angleReach r hν hS ha hl hn hu hW ht he hp hQ) hact hcov
    (q.planar.matrix _ Metric.isOpen_ball Metric.isBounded_ball)
    hΔ hU hs hs' ((hb' θ hθ).1.trans_lt hk) hfit).trans hsmall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
