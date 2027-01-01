module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Joint

/-! Basic sparse-path operations on actual conditional laws. The comparison of observation supports in Post is made on one common configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density)
open Magnetic.Word.Track (report Sides)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T : Finset Site} {a : Cell} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}

def Support (B j : ℕ) (i : ℤ) (S : Finset Site) :=
  i.natAbs ≤ B*j ∧ S ⊆ box (Probe.size B j)

def Near (B j : ℕ) (F : Kernel (↥S → A) I) : Prop :=
  ∃ u : Site, ‖u‖ ≤ Real.exp (B*(j:ℝ)) ∧
    ∃ N ≤ j^B, ∃ T, T ⊆ StatisticalMechanics.move u (box N) ∧
    ∃ (ht : T ⊆ S) (G : Kernel (↥T → A) I), F.mass = G.mass ∘ project ht

def Post (G : Kernel (↥T → A) J) (F : Kernel (↥S → A) I) :=
  ∃ p : Kernel J I, ∀ x : Site → A, ∀ i : I, F.mass (fun y => x y.val) i =
    ∑ z, G.mass (fun y => x y.val) z * p.mass z i

def advance (K : Channel (width m) A) (F : Kernel (↥S → A) I) :
    Kernel (↥(K.support S) → A) I where
  mass x i := ∑ y, (K.block S x).mass y * F.mass y i
  nonneg x i := sum_nonneg fun y _ => mul_nonneg ((K.block S x).positive y).le (F.nonneg ..)
  one x := by rw [sum_comm]; simp only [← mul_sum,F.one,mul_one,(K.block S x).total]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace
end
