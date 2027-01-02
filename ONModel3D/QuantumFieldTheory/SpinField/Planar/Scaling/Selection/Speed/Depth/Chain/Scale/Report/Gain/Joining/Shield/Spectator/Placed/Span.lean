module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Keeps
import Mathlib.Tactic.Linarith

/-! Leave one uniformly small fraction of the mesh between the compact observer and every retained cell. Each polynomial made from this observer uses the same fraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open MeasureTheory Filter Finset Critical Network Network.Flow
open Recovery.Strong.Magnetic (Window info)
open Letter.Period.Magnetic.Initial (Good Polynomial channels)
open Letter.Period.Magnetic.Report (Grading)
open Stress.Multiple.Expansion.Window (placeTest placeTest_support)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point Config)
open Precision
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {m M N ℓ : ℕ} {d : ℝ}
    {O : Set (Point 2)} {V : Finset Site}

open Precision.Visit (chartLayout parent dilation dilation_width)
open Letter.Period.Magnetic.Report (center)

structure Span (F : Frame κ) (ℓ : ℕ) (V : Finset Site) (N : ℕ) : Prop where
  subset : V ⊆ box N
  small : (Recovery.Letter.Bump.mesh N).val ≤ (Slot.scale F ℓ).val
  period : ∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p
  border : ∀ x : ↥V, ‖Letter.Period.Magnetic.Report.center (m := N)
      ⟨x.val,subset x.property⟩‖ + (Recovery.Letter.Bump.mesh N).val / 2 ≤ 3/8

namespace Span

variable (h : Span F ℓ V N) (f : Window O)

def layout := chartLayout ℓ h.subset h.small h.period h.border

def region (V : Finset Site) (F : Frame κ) (N : ℕ) : Set Item :=
  {a | ∀ z ∈ V, (Recovery.Letter.Bump.mesh N).val/2 + F.protect * a.last F.ratio.val ≤ ‖a.center - (Recovery.Letter.Bump.mesh N).val • embed z‖}

theorem avoid : Avoid h.layout (region V F N) := by
  intro a ha i
  change (dilation F ℓ N).val * ((Slot.scale F ℓ).val/2) + _ ≤ _
  rw [dilation_width]
  exact ha (V.equivFin.symm i).val (V.equivFin.symm i).property

def Covers (V : Finset Site) (d : ℝ) (N : ℕ)
    (g : Letter.Period.Magnetic.Initial.Layout F (3/8) (1/4)) : Prop :=
  ∀ j, ∀ x ∈ tsupport ⇑(Probe.channel d N f.val j), ‖x‖ ≤ 1/4 ∧ ∀ z ∈ V,
    (Recovery.Letter.Bump.mesh N).val/2 + F.protect*g.fraction ≤
      ‖x - (Recovery.Letter.Bump.mesh N).val • embed z‖

theorem select (G : Grading F m) (hA : 1 ≤ F.protect) (hm : 0 < m) (ℓ : ℕ)
    (ho : Outside V O) (d : ℝ) : ∃ N, Span F ℓ V N ∧
      ∃ g : Letter.Period.Magnetic.Initial.Layout F (3/8) (1/4), Covers f V d N g := by
  obtain ⟨M,hM,hf⟩ := encompass V f
  obtain ⟨e,he,he'⟩ := ho.margin f
  obtain ⟨N,hN,hd,hp⟩ := Visit.fit G ℓ hm (2*M+1)
  obtain ⟨hV,hb⟩ := Placed.border hM hN
  let a := (Recovery.Letter.Bump.mesh N).val
  have ha : 0 < a := (Recovery.Letter.Bump.mesh N).property
  obtain ⟨g,hg⟩ := Probe.narrow hA (mul_pos ha he)
  refine ⟨N,⟨hV,hd,hp,hb⟩,g,?_⟩
  intro j x hx
  obtain ⟨y,hy,rfl⟩ := placeTest_support d (Recovery.Letter.Bump.mesh N) 0
    (hasCompactSupport_projectTest f.property.1 j) hx
  have hy' := tsupport_projectTest_subset (N := 2) j f.val hy
  dsimp only
  rw [add_zero]
  refine ⟨?_,fun z hz => ?_⟩
  · rw [norm_smul_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left ((hf y hy').trans
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/2))) ha.le).trans (Probe.small M hN).le
  rw [← smul_sub,norm_smul_of_nonneg ha.le]
  have he₁ := mul_le_mul_of_nonneg_left (he' y hy' z hz) ha.le
  rw [mul_add,mul_one_div] at he₁
  exact (add_le_add le_rfl hg).trans he₁

end Span

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
