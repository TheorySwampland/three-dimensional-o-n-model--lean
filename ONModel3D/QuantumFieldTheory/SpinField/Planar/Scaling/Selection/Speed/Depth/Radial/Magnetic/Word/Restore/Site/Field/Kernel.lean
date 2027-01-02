module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Kernel.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Stencil
import Mathlib.Tactic.Ring

/-! Reindex, translate and dilate the exact points and their own reference
units together. The resulting kernel is the prescribed stationary value. -/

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

open QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin Tensor)
open Stress.Insertion.Radial (reindex)
open Magnetic.Word.Geometry (scene)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Network.Flow.Grade (law_word)
open Letter.Period.Magnetic.Short (locations)
open Finset

variable {k : Kernel 2} {δ t : ℝ} {q : ℕ} {κ : Type} {F : Frame κ}

theorem reindex_kernel (hk : (magneticExtension k).IsConformal (fun _ => δ))
    (l : Fin n → Fin 2) (d : Fin n → ℝ) {x : Config 2 n} (hx : Function.Injective x)
    (e : Fin q ≃ Fin n) :
    weightedKernel k δ (l ∘ e) (d ∘ e) (x ∘ e) = weightedKernel k δ l d x := by
  have h := reindex hk l hx e
  rw [Stress.Insertion.Radial.spin,Stress.Insertion.Radial.spin,
      magneticExtension_spin,magneticExtension_spin] at h
  rw [weightedKernel,weightedKernel,h]
  exact congrArg (· * _) (Fintype.prod_equiv e _ _ fun _ => rfl)

theorem move_kernel (hk : (magneticExtension k).IsConformal (fun _ => δ))
    (l : Fin n → Fin 2) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {x : Config 2 n} (hx : Function.Injective x) (ht : 0 < t) (z : Point 2) :
    weightedKernel k δ l (fun i => t*d i) (fun i => t • x i + z) =
      weightedKernel k δ l d x := by
  have h := (hk.primary n (.inl ∘ l) x hx).1 1 z t (by simp) ht
  have hl : ScalarStressKernel.transform 1 ∘ (.inl ∘ l) =
      (.inl ∘ l : Fin n → Fin 2 ⊕ Tensor) := rfl
  rw [hl] at h
  simp only [magneticExtension_spin,ScalarStressKernel.dimension,Function.comp_apply,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Matrix.one_mulVec] at h
  unfold weightedKernel
  have hm : (∏ i, (t*d i)^δ) = (∏ i : Fin n, t^δ * (d i)^δ) :=
    prod_congr rfl fun i _ => Real.mul_rpow ht.le (hd i).le
  rw [hm,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,h,Real.rpow_neg ht.le]
  rw [mul_comm (n:ℝ),Real.rpow_mul_natCast ht.le,mul_mul_mul_comm,
    mul_inv_cancel₀ (pow_pos (Real.rpow_pos_of_pos ht _) _).ne',one_mul]

theorem stencil_kernel (hk : (magneticExtension k).IsConformal (fun _ => δ))
    (b : Book κ) (u : F.Tone) (w : Contact.Words u)
    (hi : Function.Injective (Stencil.drawn b.unit u w).x) :
    let S := Stencil.drawn b.unit u w
    weightedKernel k δ S.c (fun i => (S.d i).val) S.x =
      Contact.stationaryPoint k δ b u w := by
  intro S
  let f := Cut.label b.unit F.ratio.val F.ratio.property (scene u)
  let W := Network.Flow.Mark.Source.list f w
  let z := Signal.shift F.ratio.val (scene u)
  have he : locations W = fun i => S.x i + z := by
    funext i
    change (f (w.toList.get i)).1 = Signal.place F.ratio.val (scene u) (w.toList.get i) + _
    unfold f
    rw [Signal.place,sub_add_cancel,Cut.label_loc]
  have hc : (fun i => (W.2 i).color) = S.c :=
    funext fun _ => Cut.label_color b.unit _ F.ratio.property _ _
  have hI : Network.Flow.Mark.Interior W := by
    refine ⟨Network.Flow.Mark.Source.list_plain _ _,?_⟩
    change Function.Injective (locations W)
    rw [he]
    exact fun _ _ h => hi (add_right_cancel h)
  have hv := law_word hk hI
  change _ = Network.Flow.Mark.moment (Network.Flow.Grade.law k δ) W
  rw [hv,hc]
  have hs := move_kernel hk S.c (d := fun i => (S.d i).val) (fun i => (S.d i).property)
    hi one_pos z
  simp only [one_mul,one_smul] at hs
  rw [← hs,← he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
