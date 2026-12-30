module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Stock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Screening on one lattice of integer width N. A positive field of
fixed strength on a ball of radius R reduces the influence of any source
outside the ball by an arbitrary power of R, as long as all widths up
to R N carry good annuli. The sensor may be concentrated at a point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh)
open Scaling.Thermal.Dose (arm)
open Collision (Window UnitFn)
open Sphere
open Sphere.Probe (transverse zero_window mean)
open Sphere.Probe.Box (weights weights_nonneg pair_limit)
open Sphere.Barrier (Floor.support Floor.value Floor.zero)
open Sphere.Barrier.Shell (loss)
open Critical (mem_box_norm)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {ε K δ m R : ℝ} {N n q k : ℕ} {a f g : RealTest}

/-- Every width between q N and R N carries a good annulus. -/
@[expose] def Clear (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε K : ℝ) (N : ℕ) (R : ℝ) : Prop :=
  ∀ r : ℕ, N ≤ r → (r:ℝ) ≤ R*N → Good ν ε K r

/-- The total weight of a sensor on every finite part of the lattice. -/
@[expose] def Mass (z : UnitFn) (N : ℕ) (f : RealTest) (m : ℝ) : Prop :=
  ∀ Ω : Finset Site, ∑ i, weights z (mesh N) Ω f i ≤ m

theorem support (z : UnitFn) (hN : 0 < N) {Λ : Finset Site}
    (hf : ∀ x, 1 < ‖x‖ → f x = 0) (i : ↥Λ) (hi : i.val ∉ box N) :
    weights z (mesh N) Λ f i = 0 := by
  have hs : 1 < ‖OrderedPhase.samplePoint (inverseMesh (mesh N)) i.val‖ := by
    have h : ‖OrderedPhase.samplePoint (inverseMesh (mesh N)) i.val‖ = (mesh N).val * ‖i.val‖ := by
      rw [samplePoint_inverseMesh]
      exact norm_sample_site (mesh N) i.val
    rw [h,Stress.Fixed.Construction.Response.mesh_val hN,← div_eq_inv_mul,
      one_lt_div (Nat.cast_pos.mpr hN)]
    exact lt_of_not_ge fun he => hi (mem_box_norm.mpr he)
  rw [weights,hf _ hs,mul_zero]

theorem screen (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (z : UnitFn)
    (hN : 8 ≤ N) (hq : 3 ≤ q) (hδ : 0 < δ) (hε : 0 < ε)
    (hc : Clear ν ε K N ((1024^n*q : ℕ):ℝ))
    (hb : ∀ r, q*N ≤ r → K / Report.unit ν r ≤ δ * Report.scale z N)
    (ha : Window a) (hf : Window f) (hg : Window g)
    (hi : ∀ x, 1 < ‖x‖ → f x = 0) (hm : Mass z N f m)
    (h₁ : ∀ x, ‖x‖ ≤ ((1024^n*q : ℕ):ℝ) → δ ≤ a x)
    (h₂ : ∀ x, ‖x‖ ≤ ((1024^n*q : ℕ):ℝ) → g x = 0) :
    let M := law ν S z (mesh N)
    transverse M a f g ^ 2 ≤ loss (1+ε)^n * (arm betaChi (box N) 0 * m)^2 * transverse M 0 g g := by
  intro M
  have hp : 0 < N := by omega
  have hst := stock (n := n) (R := q*N) (δ := δ * Report.scale z N) (fun r h h' => hc r
    ((Nat.le_mul_of_pos_left _ (by omega)).trans h) (by exact_mod_cast h'.trans_eq (by ring))) hb
  refine le_of_tendsto_of_tendsto ((pair_limit hν hS z (mesh N) ha hf hg).pow 2)
    ((pair_limit hν hS z (mesh N) zero_window hg hg).const_mul _) ?_
  filter_upwards [hst,eventually_ge_atTop (box (q*N)),
    eventually_ge_atTop ({0} : Finset Site)] with Ω hΩ hbox hz
  let o : ↥Ω := ⟨0,hz (Finset.mem_singleton_self _)⟩
  have hz' : weights z (mesh N) Ω 0 = 0 := by funext i; simp [weights]
  have hn := weights_nonneg z (mesh N) Ω hf
  rw [hz']
  have he := attenuate (s := N) (δ := δ * Report.scale z N) o (hN.trans (Nat.le_mul_of_pos_left _ (by omega)))
    (by nlinarith only [hN,hq]) hbox (lt_add_of_pos_right _ hε)
    (mul_nonneg hδ.le (Report.scale_pos z N).le) hΩ
    (weights_nonneg z (mesh N) Ω ha) hn (weights_nonneg z (mesh N) Ω hg)
    (support z hp hi)
    (fun i hm => Floor.value z hp h₁ i (by rwa [mul_assoc]))
    (fun i hm => Floor.zero z hp h₂ i (by rwa [mul_assoc]))
  refine he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (Sphere.Barrier.Shell.loss_nonneg (lt_add_of_pos_right _ hε)) n))
    (Sphere.Barrier.Shell.zero_nonneg o _))
  have harm : 0 ≤ arm betaChi (box N) 0 := (abs_nonneg _).trans (wall_le N 0 (fun _ => XY.axis))
  exact pow_le_pow_left₀ (mul_nonneg harm (Finset.sum_nonneg fun i _ => hn i))
    (mul_le_mul_of_nonneg_left (hm Ω) harm) 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
