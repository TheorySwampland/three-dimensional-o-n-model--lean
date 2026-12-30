module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Sample

/-! Two-level sampling assumptions used to transfer the positive part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω Θ U V W : Type} [Fintype Ω] [Fintype Θ] {R' R : ℕ} [Nonempty V]

/-- Two coarse words matching beyond the central box. -/
def Matches (y z : Word V (8*R)) : Prop :=
  ∀ j ∉ box (2*R), Carrier.extend y j = Carrier.extend z j

/-- The conditional sampling law for one fixed phase. -/
abbrev Pairing (V Ω : Type) [Fintype Ω] (R : ℕ) :=
  Word V (8*R) → Word V (8*R) → Sample Ω

/-- At a nearby site the left reading is localized in the left coarse word. -/
def Nearby (T : Pairing V Ω R) (f : Ω → W) (i : Site) (m : ℕ) : Prop :=
  ∀ y z, Matches y z → ∀ v, slice i m y = slice i m v →
    ∀ g : W → ℝ, (T y z).left (g ∘ f) = (T v v).left (g ∘ f)

/-- Away from the central box one can use the right coarse word. -/
def Distant (T : Pairing V Ω R) (f : Ω → W) : Prop :=
  ∀ y z, Matches y z → ∀ g : W → ℝ, (T y z).left (g ∘ f) = (T z z).left (g ∘ f)

namespace Joint

variable (J : Joint Ω Θ U V R' R) [Nonempty U] [MeasurableSpace U] [MeasurableSpace V]

/-- The expression obtained by replacing the true prefix logs on the
right by their local approximations. -/
def adjusted (p : Letters U) (F : ∀ k, Word U k → ℝ) (L' L : ℕ)
    (t : Θ) (x z : Ω) : ℝ :=
  (∑ i ∈ box (3*R+2*L), (J.A t i x - J.A t i z)) -
    defect p F L' (3*R'+2*L') (J.X x) (J.X z)

/-- Requirements on one draw. Only the equal-word experiments need
calibration against the true posterior. -/
structure Draw [Fintype V] (T : Θ → Pairing V Ω R) (p : Letters U) (q : Letters V)
    (F : ∀ k, Word U k → ℝ) (L' L M' M : ℕ) (H E : ℝ) : Prop where
  right : ∀ t y z, Matches y z → ∀ f, (T t y z).right f = J.posterior q z f
  self : ∀ t B, 0 ≤ B → ∀ f : Ω → ℝ, (∀ x, |f x| ≤ B) →
    ∑ y, entries q (box (8*R)) y * |(T t y y).left f - J.posterior q y f| ≤ B*E
  outer : ∀ t y z, Matches y z → ∀ x w, (T t y z).prob x w ≠ 0 →
    ∀ j ∉ box (2*R'), Carrier.extend (J.X x) j = Carrier.extend (J.X w) j
  localA : ∀ t i, i ∈ box (3*R+2*L) →
    Nearby (T t) (J.A t i) i (M*L^4) ∨
    (Distant (T t) (J.A t i) ∧ ∀ y z : Word V (8*R), Matches y z → slice i (3*L) y = slice i (3*L) z)
  localX : ∀ t j, j ∈ box (3*R'+2*L') →
    (∃ i ∈ box (3*R+2*L), Nearby (T t) (slice j (M'*L'^4) ∘ J.X) i (M*L^4)) ∨
    Distant (T t) (slice j (M'*L'^4) ∘ J.X)
  bound : ∀ t y z, Matches y z → ∀ x w, (T t y z).prob x w ≠ 0 →
    |J.adjusted p F L' L t x w| ≤ H
  comparison : ∀ t, ∃ e : Ω → ℝ, (∀ x, 0 ≤ e x) ∧ J.Q.mean e ≤ E ∧
    ∀ y z, Matches y z → (T t y z).mean (J.adjusted p F L' L t) ≤
      Real.log (entries q (box (8*R)) y / entries q (box (8*R)) z) + J.posterior q z e

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
