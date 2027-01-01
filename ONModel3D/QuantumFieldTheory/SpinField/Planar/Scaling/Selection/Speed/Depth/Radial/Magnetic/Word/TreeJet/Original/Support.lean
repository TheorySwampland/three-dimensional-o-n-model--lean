module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Observation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original spins used by a private test are in the tiles above its
actual input sites. No locality assumption is imposed on unused letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Report (Reads Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)

namespace Kernel

def Uses (Y : Kernel (↥S → A) I) (D : Set Site) :=
  ∀ y z, (∀ i : ↥S, i.val ∈ D → y i = z i) → Y.prob y = Y.prob z

def cells (S : Finset Site) (D : Set Site) := univ.filter (fun i : ↥S => i.val ∈ D)

variable {Y}

omit [Fintype A] in
theorem Uses.reads (h : Y.Uses D) (i : I) : Reads (cells S D) (fun y => Y.prob y i) :=
  fun y z e => congrFun (h y z (fun k hk => e k (mem_filter.mpr ⟨mem_univ _,hk⟩))) _

theorem Uses.obs (h : Y.Uses D) {U : Set Site}
    (hu : ∀ i ∈ D, ↑(Block.tile 0 L i) ⊆ U) (i : I) : DependsOn (Y.obs P i) U := by
  intro σ τ e
  apply Law.array_local (p := fun a : ↥S => P.read σ a.val)
    (q := fun a : ↥S => P.read τ a.val) (h.reads i)
  intro a ha
  ext z
  exact P.support a.val z (fun x hx => e x (hu a.val (mem_filter.mp ha).2 hx))

theorem Uses.value (h : Y.Uses D) {U : Set Site}
    (hu : ∀ i ∈ D, ↑(Block.tile 0 L i) ⊆ U) (f : I → ℝ) : DependsOn (Y.value P f) U :=
  fun _ _ e => sum_congr rfl fun i _ => congrArg (· * f i) (h.obs P hu i e)

theorem Uses.inside {V : Finset Site} (h : Y.Uses ↑V) (f : I → ℝ) :
    DependsOn (Y.value P f) ↑(Block.region 0 L V) :=
  h.value P (fun _ hi => Block.tile_subset hi) f

theorem Uses.outside {V : Finset Site} (h : Y.Uses (V : Set Site)ᶜ) (f : I → ℝ) :
    DependsOn (Y.value P f) (Block.region 0 L V : Set Site)ᶜ := by
  apply h.value P _ f
  intro i hi x hx he
  have h₁ := Block.mem_region.mp he
  rw [Block.mem_tile.mp hx] at h₁
  exact hi h₁

omit [Fintype A] in
theorem Uses.mono (h : Y.Uses D) (he : D ⊆ E) : Y.Uses E :=
  fun _ _ hz => h _ _ fun i hi => hz i (he hi)

end Kernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
