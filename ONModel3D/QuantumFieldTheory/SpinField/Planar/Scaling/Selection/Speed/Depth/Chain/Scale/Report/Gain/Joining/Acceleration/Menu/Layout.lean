module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Position
import Mathlib.Tactic.Linarith

/-! Work in the same graph space before and after juxtaposition.
The independent input cubes have fixed sizes as the child grid
becomes finer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide}
    {m j n : ℕ}

structure Fits (F : Frame κ) (u r : ℝ) (m j n : ℕ) (p : Flow.Pattern) : Prop where
  inside : ∀ i, ‖location r (scale F j).val m (p.point i)‖ + (scale F n).val*u ≤ u
  apart : ∀ i i', i ≠ i' → (scale F n).val*u + (scale F n).val*u ≤
    ‖location r (scale F j).val m (p.point i) - location r (scale F j).val m (p.point i')‖

variable {p : Flow.Pattern}

def Fits.layout (hf : Fits F u r m j n p) : Layout F u u p.size where
  center i := location r (scale F j).val m (p.point i)
  scale _ := scale F n
  small _ := Slot.scale_le_one F _
  period _ := ⟨_,Slot.scale_lattice F _⟩
  inside := hf.inside
  apart := hf.apart

theorem Fits.injective (hf : Fits F u r m j n p) (hu : 0 < u) :
    Function.Injective (fun i => picked r (scale F j).val m (p.point i)) := by
  intro i i' hi
  by_contra hne
  have he := hf.apart i i' hne
  unfold location at he
  dsimp only at hi
  rw [hi,sub_self,norm_zero] at he
  linarith only [he,mul_pos (scale F n).property hu]

variable {ι : Type} {l : Filter ι}

theorem Size.fits (b : Size F r j n) (hu : 1/3 ≤ u) (hu' : u < 1/2)
    {M : ι → ℕ} (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    (hp : p.Clear F.protect F.ends.unit) (hs : ∀ i, QFTInfra.Foundation.radius (p.point i) < 1/2) :
    ∀ᶠ i in l, Fits F u r (M i) j n p := by
  have ht i := b.limit hm (hs i)
  have hi : ∀ᶠ i in l, ∀ a, ‖location r (scale F j).val (M i) (p.point a)‖ +
      (scale F n).val*u ≤ u := by
    refine eventually_all.mpr fun a => (((ht a).norm).add_const _).eventually_le_const ?_
    rw [norm_smul_of_nonneg (scale F j).property.le]
    have hh := mul_lt_mul_of_pos_left
      ((Current.Multiple.norm_le_radius _).trans_lt (hs a)) (scale F j).property
    linarith only [hh,b.inner,b.small,hu,b.narrow,mul_lt_mul_of_pos_left hu' (scale F n).property]
  have he : ∀ᶠ i in l, ∀ a a', a ≠ a' → (scale F n).val*u + (scale F n).val*u ≤
      ‖location r (scale F j).val (M i) (p.point a) -
        location r (scale F j).val (M i) (p.point a')‖ := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun a' => ?_
    by_cases hne : a = a'
    · exact .of_forall fun _ h => (h hne).elim
    exact (((ht a).sub (ht a')).norm.eventually_const_le
      (b.distinct hu' (hp a a' hne))).mono fun _ hi _ => hi
  filter_upwards [hi,he] with _ hx hy using ⟨hx,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
