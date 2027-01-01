module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Block

/-! Forget the added coarse rim after drawing the hidden letters. A single private postprocessing produces the required record and all fine rim letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

variable {R W : Finset Site}

theorem draw_packed [Nonempty A] (hr : K.support R ⊆ S)
    (hv : K.support (R ∪ W) ⊆ V) (G : Kernel (↥R → A) J)
    (x : Site → A) (f : J → ℝ) :
    (∑ y, (draw hv (packed G W)).mass (fun v => x v.val) y * f y.1) =
      (K.block R (project hr (fun v => x v.val))).mean
        (fun z => ∑ j, G.mass z j * f j) := by
  rw [draw_sum]
  simp_rw [packed,retain_sum]
  exact marginal subset_union_left hv (fun v => x v.val) (fun z => ∑ j, G.mass z j * f j)

def private_read (U W : Finset Site) (f : J → Kernel (↥T → A) I) :
    Kernel ((J × (↥W → A)) × (↥(T ∪ U) → A)) I where
  mass y := (f y.1.1).mass (project subset_union_left y.2)
  nonneg y := (f y.1.1).nonneg _
  one y := (f y.1.1).one _

set_option maxHeartbeats 1200000 in
theorem project_layer [Nonempty A] (hr : K.support R ⊆ S) (ht : T ⊆ S)
    (hv : K.support (R ∪ W) ⊆ V) (hu : T ∪ U ⊆ V)
    (F : Kernel (↥S → A) I) (G : Kernel (↥R → A) J) (f : J → Kernel (↥T → A) I)
    (he : ∀ x i, F.mass x i = (K.block R (project hr x)).mean
      (fun z => ∑ j, G.mass z j * (f j).mass (project ht x) i)) :
    Post (retain (draw hv (packed G W)) (project hu)) (packed F U) := by
  refine ⟨retain (private_read U W f) (fun v => project subset_union_right v.2),fun x i => ?_⟩
  rw [retain_sum]
  let e := (point (id : (↥U → A) → (↥U → A))).mass (fun v => x v.val) i.2
  let g := fun j => (f j).mass (project ht (fun v => x v.val)) i.1 * e
  refine Eq.trans ?_ (draw_packed hr hv G x g).symm
  change F.mass (fun v => x v.val) i.1 * e = _
  rw [he]
  simp only [Law.mean,g,sum_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
