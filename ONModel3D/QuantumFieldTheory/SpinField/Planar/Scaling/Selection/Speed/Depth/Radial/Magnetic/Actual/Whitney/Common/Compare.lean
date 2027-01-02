module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Join
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Localize the two actual expansion laws to obtain the same bounded reading with a prescribed error in each law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Nest (law total response localValue)
open Update.Clip (order reach)
open WordJet (read)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p p' q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hp' : ∀ S x, 0 < entries p' S x} {hz : ∀ S x, 0 < entries z S x}
    {ε C y : ℝ} {I : ℕ} {h : s ≤ N}
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Chain.Scale.Report.Gain.Carrier.Tier (zero_decays)
open Update (central)

variable {F G : Word A (combine s m) → ℝ}

omit [Nonempty A] in
set_option maxHeartbeats 1000000 in
theorem compare (hk : 2 ≤ k) (hy : 0 < y) (hu : 4*y ≤ 1)
    (hC : 0 < C) (hd : 2*(n+1) ≤ d)
    (hc₁ : cost d*y^(n+1) ≤ y^n)
    (hc₂ : 2*(C+cost d)*y^(n+1) ≤ y^n)
    (hs : Source hc hp hq hz h H d I (Real.sqrt y))
    (tilt : Finite.Tilt d k I C) (ht : K.push q = z)
    (hH : Moment (table q hq (box (combine N m))) I y (energy H (combine N m)))
    (h₀ : Decays q (order d k) δ (y^3) H)
    (hV : Decays p (order d k) δ (y^5) V)
    (h₁ : Local hc hp hp' h r d k δ y (y^(n+1)))
    (h₂ : Local hc hq hz h r d k δ y (y^(n+1)))
    (he : Bounds.Covers hp hq (order d k) y (n+1)
      (energy V (combine s m)) (energy (sharpen p q V) (combine s m)))
    (hf : Observation (m := m) (s := s) hp hq r (order d k) δ (y^(n+1)) F G) :
    Holds hp' hz h k (Finite.limit d) (y^n)
      (localValue hc hp d V F) (localValue hc hq d (H+sharpen p q V) G) := by
  have ho : 1 ≤ order d k := (show 1 ≤ k by omega).trans (le_max_left ..)
  obtain ⟨hv,hw⟩ := tiny_field hy hu hp hq hV ho
  obtain ⟨B,hB,hb₁,hb₂⟩ := he
  obtain ⟨X,hX,hx₁,hx₂⟩ := hf.shared
  have hz' : Decays p (order d k) δ (y^3) 0 := (zero_decays ho).mono
    le_rfl le_rfl (pow_nonneg hy.le _)
  have hp'' := h₁ hz' hv hB hX hb₁ hx₁ hf.left
  rw [zero_add] at hp''
  exact join (by omega) hy (by linarith only [hu]) hC hd hc₁ hc₂ hs tilt ht hH hB hX hp''
    (h₂ h₀ hw hB hX hb₂ hx₂ hf.right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common
end
