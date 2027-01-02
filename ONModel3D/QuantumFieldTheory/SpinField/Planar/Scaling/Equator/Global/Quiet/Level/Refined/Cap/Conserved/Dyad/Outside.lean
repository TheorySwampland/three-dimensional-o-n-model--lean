module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Dyad.Direction
import Mathlib.Tactic.FinCases

/-! Keep a pair of exterior magnetic points in a fixed chart. The raw reflected state and the state normalized for an interior test are both smooth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Multiple.Expansion (outerState outerState_pair)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ray (read jet)
open Pulse (shift_zero shift_smooth label)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {m i : Fin 2}
    {k : ℕ} {x y z : Config 2 2} {p : Point 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


def Outside (y : Config 2 2) : Prop := Function.Injective y ∧ ∀ i, 1 < radius (y i)

theorem Outside.ne (hy : Outside y) (i : Fin 2) : y i ≠ 0 := exterior_ne hy.2 i

theorem Outside.good (hy : Outside y) : Good (inversion ∘ y) :=
  (external (label 0 2) hy.1 hy.2).good

theorem outside (hx : Good x) : Outside (inversion ∘ x) :=
  ⟨inv_injective.comp hx.1,(hx.word (label 0 2)).outside⟩

theorem Outside.eventually (hy : Outside y) : ∀ᶠ z in 𝓝 y, Outside z := by
  have hi := (Stress.Fixed.Construction.isOpen_injective_config 2).mem_nhds hy.1
  have he : ∀ᶠ z in 𝓝 y, ∀ i, 1 < radius (z i) := eventually_all.mpr fun i =>
    (continuous_radius.comp (continuous_apply i)).continuousAt.eventually_const_lt (hy.2 i)
  filter_upwards [hi,he] with z hi he
  exact ⟨hi,he⟩

theorem shift_near (x : Config 2 2) (i : Fin 2) : Tendsto (Pulse.shift x i) (𝓝 0) (𝓝 x) := by
  simpa only [Pulse.shift_zero] using (shift_smooth x i).continuous.tendsto 0

theorem Outside.inj (hx : Good x) (hy : Outside y) :
    Function.Injective (Fin.append x y) :=
  Fin.append_injective_iff.mpr
    ⟨hx.1,hy.1,fun i j he => ((hx.2.2 i).trans (hy.2 j)).ne (congrArg radius he)⟩

theorem Outside.append_ne (hx : Good x) (hy : Outside y) (i : Fin (2+2)) :
    Fin.append x y i ≠ 0 := by
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hx.2.1 i
  | right i => rw [Fin.append_right]; exact hy.ne i

def inside (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (m : Fin 2) :=
  state G Δ (label m 2)

def externalPair (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (m : Fin 2) :=
  outerState G Δ (label m 2)

theorem inversion_smooth (hn : ∀ i, y i ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : Config 2 2 => inversion ∘ u) y :=
  contDiffAt_pi.mpr fun i => (UniqueCFT.Kelvin.inv_smooth (hn i)).comp y
    (contDiffAt_apply ℝ _ i y)

include hc in
theorem outside_smooth (m : Fin 2) (hy : Outside y) : ContDiffAt ℝ ∞ (externalPair G Δ m) y := by
  have hi := inversion_smooth hy.ne
  exact (((scale_smooth hy.good Δ Finset.univ).comp y hi).smul
    ((state_smooth hc (label m 2) hy.good).comp y hi))

theorem external_inner (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (m : Fin 2) (x : Config 2 2) :
    externalPair G Δ m (inversion ∘ x) = Stress.Insertion.Radial.size Δ x • inside G Δ m x := by
  have he : inversion ∘ inversion ∘ x = x := funext fun _ => inv_twice _
  change Stress.Insertion.Radial.size Δ (inversion ∘ inversion ∘ x) • state G Δ (label m 2)
    (inversion ∘ inversion ∘ x) = _
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad
end
