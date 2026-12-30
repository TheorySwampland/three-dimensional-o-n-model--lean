module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Ray

/-! A moving spin with a centered two-leg test at the origin.
When the spin alone reads zero, only two length-three words
remain after expansion. -/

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
open Substitute (pulse atom pegs pitch weight gain)
open Buffer (shrink shrink_pos)
open Truncate (Strong high)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {m : Scale ν S hS p Q} {r : Bond.Radial Q Δ μ} {W : Ultrafilter ℕ}
    {s : ℝ} {u : ℕ → Site} {w : ℕ → ℕ} {l : ℕ → Observable → ℝ}


def poleTest (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ)
    (u : ℕ → Site) (n : ℕ) : Observable := fun σ => m.unit r n * (σ (u n)).val 0

theorem pole_continuous (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ) (u : ℕ → Site) (n : ℕ) :
    Continuous (poleTest m r u n) := by unfold poleTest; fun_prop

def triple (z : Site) (w : ℕ) : Fin 3 → Site := Fin.cons z (pegs w)

theorem pole_read {y : Magnetic r.K Δ} (hl : m.Represents r l W y)
    (hu : Tendsto (fun n => m.atSite n (u n)) atTop (𝓝 (site i))) :
    Tendsto (fun n => l n (poleTest m r u n)) W (𝓝 ⟪y,pole r.K Δ (site i)⟫_ℝ) := by
  rw [pole_word (site_ne i) (site_inside i)]
  let a := Layer.one (site i) (site_ne i) (site_inside i) 0
  have h : m.Tracks a (fun n _ => u n) := tendsto_pi_nhds.mpr fun _ => hu
  refine (hl a _ h).congr fun n => congrArg (l n) ?_
  funext σ
  change (∏ _ : Fin 1, m.unit r n * (σ (u n)).val 0) = _
  rw [Fin.prod_univ_one]
  rfl

theorem triple_track (hu : Tendsto (fun n => m.atSite n (u n)) atTop (𝓝 (site i)))
    (hs : 0 < s) (hs' : s < 1)
    (hw : Tendsto (fun n => (pitch (w n):ℝ)/m.u n) atTop (𝓝 (shrink*s))) (j : Fin 2) :
    m.Tracks (front i hs hs' j) (fun n => triple (u n) (w n)) := by
  have h := Substitute.pegs_limit hw
  have he : Substitute.poles (shrink*s) =
      shrink • (Dose.Neutral.Dipole.doublet (half_pos hs) (by linarith only [hs']) j).point := by
    funext n
    erw [Pi.smul_apply]
    change Fin 2 at n
    fin_cases n <;>
      simp [Substitute.poles,Dose.Neutral.Dipole.doublet,Dose.Neutral.Dipole.position,
        smul_smul,mul_div_assoc]
  rw [he] at h
  refine tendsto_pi_nhds.mpr fun a => ?_
  change Fin (2+1) at a
  cases a using Fin.cases with
  | zero =>
    exact hu
  | succ j' =>
    exact tendsto_pi_nhds.mp h j'

theorem triple_single (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ)
    (u : ℕ → Site) (i : Fin 3) (hs : 0 < s) (hs' : s < 1)
    (n w : ℕ) (j : Fin 2) (σ : SpinConfiguration 2) :
    m.sample r (front i hs hs' j) (fun a => triple (u a) w) n σ =
      (m.unit r n)^2 * (poleTest m r u n σ *
        ((σ (Substitute.east w)).val j * (σ (-Substitute.east w)).val j)) := by
  change (∏ l : Fin (2+1), m.unit r n * (σ (triple (u n) w l)).val
      ((front i hs hs' j).label l)) = _
  rw [Fin.prod_univ_succ,Fin.prod_univ_two]
  change poleTest m r u n σ * (m.unit r n * (σ (Substitute.east w)).val j *
    (m.unit r n * (σ (-Substitute.east w)).val j)) = _
  ring

theorem triple_total (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ)
    (u : ℕ → Site) (i : Fin 3) (hs : 0 < s) (hs' : s < 1) (n : ℕ) (w : ℕ → ℕ) :
    (m.unit r n)^2 • (poleTest m r u n * pulse (w n)) =
      fun σ => ∑ j : Fin 2, (1:ℝ) * m.sample r (front i hs hs' j) (fun a =>
        triple (u a) (w a)) n σ := by
  funext σ
  have he (j) := triple_single m r u i hs hs' n (w n) j σ
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Substitute.pulse_sum,Finset.mul_sum,one_mul]
  exact Finset.sum_congr rfl fun j _ => (he j).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
