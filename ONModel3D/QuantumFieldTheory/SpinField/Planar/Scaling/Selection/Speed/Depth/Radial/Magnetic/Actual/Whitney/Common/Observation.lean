module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The same comparison admits both an arbitrary bounded cylinder and the central marked insertion. -/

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

structure Observation (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (r k : ℕ) (δ ε : ℝ) (F G : Word A (combine s m) → ℝ) : Prop where
  left : Nest.Test p m s r k δ 1 F
  right : Nest.Test q m s r k δ 1 G
  shared : ∃ X : Word A (combine s m) → ℝ, (∀ x, |X x| ≤ 1) ∧
    Moment (table p hp (box (combine s m))) k ε (F-X) ∧
    Moment (table q hq (box (combine s m))) k ε (G-X)

omit [Nonempty A] in
theorem cylinder (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (m k : ℕ) (h : r ≤ s) {f : Word A r → ℝ} (hf : ∀ x, |f x| ≤ 1) (hε : 0 ≤ ε) :
    Observation (m := m) (s := s) hp hq r k δ ε
      (f ∘ extract (h.trans (le_combine s m))) (f ∘ extract (h.trans (le_combine s m))) := by
  let F := f ∘ extract (h.trans (le_combine s m))
  refine ⟨Or.inl ⟨r,le_rfl,h,f,hf,rfl⟩,Or.inl ⟨r,le_rfl,h,f,hf,rfl⟩,F,fun _ => hf _,?_,?_⟩
  · exact Moment.uniform _ _ hε (by simp [F,hε])
  exact Moment.uniform _ _ hε (by simp [F,hε])

omit [Nonempty A] in
theorem marked (hk : 0 < k) (hy : 0 < y) (hu : 4*y ≤ 1)
    (hw : Decays p k δ (y^5) W)
    (he : Bounds.Covers hp hq k y n (central m s W) (central m s (sharpen p q W))) :
    Observation (m := m) (s := s) hp hq r k δ (y^n)
      (central m s W) (central m s (sharpen p q W)) := by
  have hv : y ≤ 1 := by linarith only [hu]
  obtain ⟨ha,hb⟩ := tiny_field hy hu hp hq hw hk
  obtain ⟨X,hX,h₁,h₂⟩ := he
  have h₀ : y^3 ≤ 1 := pow_le_one₀ hy.le hv
  exact ⟨Or.inr ⟨W,ha.mono le_rfl le_rfl h₀,rfl⟩,
    Or.inr ⟨_,hb.mono le_rfl le_rfl h₀,rfl⟩,X,fun x => (hX x).trans hv,h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common
end
