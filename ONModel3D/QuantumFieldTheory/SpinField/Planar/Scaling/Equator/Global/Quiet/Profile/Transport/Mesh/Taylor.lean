module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Annulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Insert a signed annular field next to a punctured local reading. The first
moment costs one factor of the amplitude, and the Taylor error costs two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Equator.Quiet.Profile.Price (Exponential envelope Hole)
open Insertion (Pricing expense)
variable {P : Pricing F.ν B} {G : Point 2 → ℝ} {q₀ : Hole}

structure Perturbation (F : Frame) (u : ℝ) (w : Site) (G : Point 2 → ℝ)
    (B e : ℝ) : Prop where
  size : e ∈ Ioc (0:ℝ) 1
  source : CompactSource G
  bound : ∀ x, |G x| ≤ B*(e/4)
  support : Annular F u w G

theorem Perturbation.neg (h : Perturbation F u w G B e) : Perturbation F u w (-G) B e :=
  ⟨h.size,⟨h.source.integrable.neg,h.source.compact.neg⟩,fun x => by
    rw [Pi.neg_apply,abs_neg]; exact h.bound x,fun x hx =>
      h.support x (fun he => hx (by rw [Pi.neg_apply,he,neg_zero]))⟩

theorem Perturbation.exponential (h : Perturbation F u q₀.x G B e)
    (hq : F.Fits q₀ (u/2)) (hr : F.Ready P u) (hf : PositiveSource f B)
    (hi : F.region q₀.x u ⊆ I) :
    Exponential (I \ q₀.core) (F.site (F.blank u q₀.x f)) (F.field G) e (P.C+P.C) := by
  have hd := h.support.covers hq hr.positive
  exact signed_window hr (hf.blank F u q₀.x) h.size h.source h.bound
    (hd.mono Finset.sdiff_subset) (hd.mono (Finset.sdiff_subset_sdiff hi q₀.core_subset))

theorem Perturbation.first (h : Perturbation F u q₀.x G B e)
    (hq : F.Fits q₀ (u/2)) (hr : F.Ready P u) (hf : PositiveSource f B) :
    Paid (F.region q₀.x u) (F.site f) (F.mask u q₀.x f (q₀.value * F.field G))
      (P.A*q₀.charge*(e*(P.C+P.C))) := by
  have hd := h.support.covers hq hr.positive
  exact (hq.mono (half_le_self hr.positive.le)).paid hr hf (Frame.covered_field hr.smooth h.source)
    (hd.field_support hr.smooth h.source) (fun _ hi => (h.exponential hq hr hf hi).linear)

theorem Perturbation.error (h : Perturbation F u q₀.x G B e)
    (hq : F.Fits q₀ (u/2)) (hr : F.Ready P u) (hf : PositiveSource f B) :
    Paid (F.region q₀.x u) (F.site f)
      (F.mask u q₀.x f (q₀.value * (F.weight G - 1 - F.field G)))
      (P.A*q₀.charge*(e^2*(P.C+P.C))) := by
  have hd := h.support.covers hq hr.positive
  have hb : IsBoundedObservable (F.weight G - 1 - F.field G) :=
    ((Frame.covered_weight hr.smooth h.source).sub (.of_continuous continuous_const)).sub
      (Frame.covered_field hr.smooth h.source)
  refine (hq.mono (half_le_self hr.positive.le)).paid hr hf hb ?_
    (fun _ hi => (h.exponential hq hr hf hi).error)
  intro σ τ ht
  exact congrArg₂ (· - ·) (congrArg (· - 1) (hd.weight_support hr.smooth h.source.integrable ht))
    (hd.field_support hr.smooth h.source ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
