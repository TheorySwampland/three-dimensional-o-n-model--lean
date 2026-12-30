module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Track

/-! A reading that kills the bare spin evaluates the magnetic
replacement of the bond through a single radial matrix element. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole shrink
open Stress.Fusion.Odd hiding site shrink
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}

open Stress.Fixed (Observable)
open Horizon (Scale)
open Substitute (pulse atom pegs pitch gain)
open Buffer (shrink shrink_pos)
open Truncate (Strong high)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {m : Scale ν S hS p Q} {r : Bond.Radial Q Δ μ} {W : Ultrafilter ℕ}
    {s : ℝ} {u : ℕ → Site} {w : ℕ → ℕ} {l : ℕ → Observable → ℝ}


def value (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ)
    (u : ℕ → Site) (l : ℕ → Observable → ℝ) (w : ℕ → ℕ) (n : ℕ) :=
  (r.unit.val)^2 * (l n (poleTest m r u n * Substitute.test ν S p (m.law n) (w n)) /
    Unit.p ν (m.u n))

theorem expand (i : Fin 3) (hs : 0 < s) (hs' : s < 1) (w : ℕ → ℕ)
    {n : ℕ} (hr : Reader (m.β n) (2*m.u n) (l n)) (hz : l n (poleTest m r u n) = 0) :
    value m r u l w n = Substitute.coefficient m (w n) n *
      ∑ j : Fin 2, l n (m.sample r (front i hs hs' j)
        (fun a => triple (u a) (w a)) n) := by
  let F := poleTest m r u n
  let c := ∫ τ, pulse (w n) τ ∂(m.law n).toMeasure
  let b := Unit.p ν (pitch (w n)) * gain ν S p (w n)
  have hc := pole_continuous m r u n
  have hy := hc.mul (Substitute.pulse_continuous (w n))
  have ht : poleTest m r u n * Substitute.test ν S p (m.law n) (w n) =
      b • (F * pulse (w n) - c • F) := by
    funext σ
    simp only [Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Substitute.test,atom,b,F,c]
    ring
  have hw := congrArg (l n) (triple_total m r u i hs hs' n w)
  erw [hr.smul _ _ hy,hr.sum Finset.univ (fun _ => (1:ℝ))
    (fun j => m.continuous_sample r (front i hs hs' j) (fun a => triple (u a) (w a)) n)] at hw
  simp only [one_mul] at hw
  erw [value,ht,hr.smul _ _ (hy.sub (hc.const_smul _)),hr.sub hy (hc.const_smul _),
    hr.smul _ _ hc,hz,mul_zero,sub_zero,← hw]
  have hv : 0 < Substitute.weight m n := Substitute.weight_pos m n
  have hp := Unit.p_pos m.base.free (m.u n)
  rw [show m.unit r n = r.unit.val * Substitute.weight m n from rfl,Substitute.coefficient]
  unfold b
  field_simp

variable (D : Data r e i)

include D in
theorem Data.value_limit {y : Magnetic r.K Δ} (hW : (W : Filter ℕ) ≤ atTop)
    (hl : m.Represents r l W y)
    (hr : ∀ᶠ n in (W : Filter ℕ), Reader (m.β n) (2*m.u n) (l n))
    (hu : Tendsto (fun n => m.atSite n (u n)) atTop (𝓝 (site i)))
    (hz : ∀ᶠ n in (W : Filter ℕ), l n (poleTest m r u n) = 0)
    (hs : 0 < s) (hs' : s < 1)
    (hw : Tendsto (fun n => (pitch (w n):ℝ)/m.u n) atTop (𝓝 (shrink*s))) :
    Tendsto (fun n => (Buffer.mass Δ (site i)*shrink^e/2) * value m r u l w n) W
      (𝓝 (ray i y e s)) := by
  have hy := tendsto_nhds_unique (pole_read hl hu) (tendsto_const_nhds.congr' (hz.mono
    fun _ h => h.symm))
  rw [D.ray_value hy hs hs']
  have hc := Substitute.coefficient_limit D.detected (mul_pos shrink_pos hs) hw
  have hj := tendsto_finsetSum Finset.univ fun j _ => hl _ _ (triple_track hu hs hs' hw j)
  refine ((hc.mono_left hW).mul hj |>.const_mul _).congr' ?_
  filter_upwards [hr,hz] with n hn hn'
  rw [expand i hs hs' w hn hn']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
