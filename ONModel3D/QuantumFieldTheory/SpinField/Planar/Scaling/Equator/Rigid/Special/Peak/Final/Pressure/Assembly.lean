module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Visit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A physical screen suffices for the full sample-dependent pressure estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source (quadratic quadratic_nonneg)
open Equator.Quiet.Profile.Insertion (cut_mem cut_compact cut_one cut_zero cut_smooth)
open Source.Motion (quadratic_norm)
open Optics (Constants)
variable {R T j e σ : ℝ}
variable {w : Window}
variable {η J : ℝ}
open Single (Station reach fixed singleCost Regular)
variable {s : Schedule F.ν B} {n m k : ℕ} {Z E : ℝ} {v₀ : Point 2 → ℝ}
open Source.Strong (Placement)
open Source.Cloud (leg)
open StatisticalMechanics
variable {τ : ℝ}
variable {n₀ n₁ : ℕ} {X₁ : ℝ}
open Delay.Central (Floor Well)
variable {o : Scene hν hS hp} {R₀ : ℝ}
open Single (Model)
open Peak (Sample)
variable {r₀ : Rates}

set_option maxHeartbeats 1000000 in
theorem assemble (hr : o.Room r₀ (1/8) 1)
    (hγ : 0 < γ) (hg : 2*γ < r₀.b_f)
    (hC : 1 ≤ C) (h₀ : 1 ≤ R₀) (hs : Screen o r₀ b C R₀) (hf : Floor ν b) :
    Result o r₀ γ := by
  obtain ⟨B,hB⟩ := Optics.constants hν
  obtain ⟨W⟩ := Single.model hν (show 0 ≤ budget B by unfold budget; positivity) o.initial.g.cost
  obtain ⟨D,hD,η,hη,N,hc⟩ := o.coefficients one_pos
  obtain ⟨δ,hδ,H,hq⟩ := o.slice r₀ hr.exponent.1 hr.width
  have h₁ : 2 ≤ (setup W.base D).H := le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : B*B^2 ≤ (setup W.base D).H :=
    (le_abs_self _).trans (le_add_of_nonneg_left zero_le_two)
  obtain ⟨n,U,hU,hu⟩ := scheduled (R₀ := R₀) hB.price.1 h₁ h₂ W.positive.le (zero_le_one.trans hC)
  have hd : 4*r₀.b₂ ≤ r₀.b := by linarith only [hr.outer.2,hr.inner.2,hr.outer.1]
  obtain ⟨T,hT⟩ := eventually_atTop.1 (((W.growth hr.exponent.1 hr.inner.1 hd hr.exponent.2).and
    (wide n hγ hg)).and (eventually_ge_atTop (2:ℝ)))
  have hl : o.Late (fun z => N ≤ z.depth ∧ z.ν ≤ η ∧ H ≤ z.depth ∧ z.ν ≤ δ ∧
      z.ν ≤ W.base.σ/2) := by
    refine ⟨max N H,min η (min δ (W.base.σ/2)),
      lt_min hη (lt_min hδ (half_pos W.base.exponent.1)),fun z _ hn hz => ?_⟩
    obtain ⟨hn,hh⟩ := max_le_iff.mp hn
    obtain ⟨hy,hδ,hz⟩ := show z.ν ≤ η ∧ z.ν ≤ δ ∧ z.ν ≤ W.base.σ/2 by
      simpa only [le_min_iff] using hz
    exact ⟨hn,hy,hh,hδ,hz⟩
  refine ⟨U,hU,((Scene.Late.and hs hl).and (Scene.Late.deep o T)).mono ?_⟩
  rintro z hz ⟨⟨hcov,hN,hη',hH,hδ',hσ⟩,hM⟩
  obtain ⟨⟨hmesh,hx,hx',hw⟩,hm⟩ := hT _ hM
  let F := o.frame r₀ z.L z.R z.j
  let w := o.window r₀ z.L z.R z.j
  have hm' : o.depth z.L z.R z.j ≤ z.j :=
    (min_le_right ..).trans ((min_le_left ..).trans (sub_le_self _ hz.2.1))
  have hmesh' : W.Mesh F w.v w.u := hmesh F hm' rfl
  have hv : w.v^(-z.ν) ≤ exp (o.depth z.L z.R z.j) := by
    have hh := Single.Model.power (b := r₀.b)
      (show 0 ≤ o.depth z.L z.R z.j by linarith only [hm])
      (by linarith only [hr.exponent.2]) hz.1.1.le hz.1.2
    rw [one_mul] at hh
    exact hh
  dsimp only
  intro t ht
  obtain ⟨hp,hc'⟩ := visit (w := w) hmesh' hD (hq z hz hH hδ') hz.1.1.le hσ hv
    (fun t ht => hc z hz hN hη' r₀ t (by rw [abs_of_nonneg ht.1]; linarith only [hm,ht.2])) ht
  exact hu (F := F) (w := w) rfl hB hp rfl hc' hmesh'.ratio
    (Cover.caps hcov h₀ hB hf ht hw) hw hx hx' ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
