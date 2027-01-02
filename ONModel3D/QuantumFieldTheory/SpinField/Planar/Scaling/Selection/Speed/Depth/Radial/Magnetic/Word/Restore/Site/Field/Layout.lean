module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Parcel
import Mathlib.Tactic.Linarith

/-! Choose one depth threshold for all moving words. The exact centers,
widths and colors are aligned with the list before any reader is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Filter Reference
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul)
open QFTInfra.Foundation (Point radius Config)
open Network.Diagram (radius_triangle radius_distance_comm)
open Seed (Stencil)
open Letter.Period.Magnetic.Short (snap)
open Selection.Return.Local.Smooth (sites)
open Survey (Index)
open scoped Classical Topology

variable {m j n g : ℕ} {x y : Point 2} {D R C ε : ℝ}

open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Magnetic.Word.Geometry (Ready)

variable {κ : Type} {F : Frame κ} {b : Book κ} {σ L c ρ : ℝ}
    {k : Kernel 2} {δ : ℝ}

structure LayoutData (m g j : ℕ) (σ L C c ρ : ℝ)
    (w : List Signal.Mark) (x : Index w → Point 2) (d : Index w → ℝ) : Prop where
  range : ∀ i, Range m g j σ L C c ρ (w.get i) (d i)
  floor : ∀ i, (w.get i).2.1 = ⌊d i⌋₊
  distinct : Function.Injective x
  placed : ∀ r : Spacing, r.val ≤ 1 → Product.Placement m g w.get x r

def LayoutAt (m g j : ℕ) (σ L C c ρ : ℝ) (k : Kernel 2) (δ : ℝ)
    (w : List Signal.Mark) (Y : ℝ) : Prop :=
  ∃ x d, LayoutData m g j σ L C c ρ w x d ∧
    weightedKernel k δ (fun i => (w.get i).2.2) d x = Y

theorem layout_step (hk : (magneticExtension k).IsConformal (fun _ => δ))
    (hg : 0 < g) (he : 0 ≤ ε) (hε : 16 ≤ (g:ℝ)*ε)
    (hr : ReadyLevel m g j σ L C c ρ)
    (s : Stencil n) (hs : s.Separate ε)
    (hd : ∀ i, (width m:ℝ)^(-(j:ℝ)/3) ≤ (s.d i).val ∧ (s.d i).val ≤ width m) :
    LayoutAt m g j σ L C c ρ k δ (s.order m j)
      (weightedKernel k δ s.c (fun i => (s.d i).val) s.x) := by
  have hv := s.injective he hs
  have hf := Layout.floor s m j
  have hR (i) : Range m g j σ L C c ρ ((s.order m j).get i) (Layout.size s m j i) :=
    hr _ _ (hd _).1 (hd _).2 (hf i)
  refine ⟨Layout.position s m j,Layout.size s m j,⟨hR,hf,Layout.distinct s m j hv,?_⟩,
    Layout.realized s m j hk hv⟩
  exact fun _ h => placement hg he hε (Layout.size_pos s m j) hf (fun i => (hR i).large)
    (Layout.rounded s m j) (Layout.apart s m j hs) h

theorem layout_uniform (hm : F.period = (width m:ℝ))
    (hτ : b.unit.val ≤ 1) (he : 0 ≤ ε) (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε)
    (hσ : 0 < σ) (hC : 1 ≤ C) (hd : 2*denominator m g ≤ C) (L : ℝ) :
    ∃ A ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ ρ ≥ (0:ℝ),
      ∀ {k : Kernel 2} {δ : ℝ}, (magneticExtension k).IsConformal (fun _ => δ) →
      ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start A (F.size t), ∀ w, Ready ε t j w →
        LayoutAt m g j σ L C c ρ k δ (marks b t j w) (stationaryPoint k δ b t w) := by
  obtain ⟨c,hc,ρ,hρ,hj⟩ := ready_level (F.period_gt.trans_eq hm) hg hσ hC hd L
  obtain ⟨D,hD,hs⟩ := Short.sizes b.unit hτ F
  obtain ⟨A,hA,hv⟩ := Contact.enlarge (F := F) hj hD
  refine ⟨A,hD.trans hA,c,hc,ρ,hρ,?_⟩
  intro k δ hk t j hj w hw
  have ht := Seed.Stencil.separate_drawn b.unit t w hτ he hw.safe
  rw [Contact.marks,Seed.Stencil.code b.unit t w hm j hw.safe,
    ← stencil_kernel hk b t w ((Seed.Stencil.drawn b.unit t w).injective he ht)]
  refine layout_step hk hg he hε (hv t j hj) _ ht ?_
  intro i
  dsimp only [Seed.Stencil.drawn]
  rw [Short.size_eq,← hm]
  exact hs t j ((Layer.later (F.size_nonneg t) hA).trans hj) _
    (hw.safe.allowed _ (Multiset.mem_toList.mp (List.get_mem _ i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
