module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Block

/-! The conditional kernel after revealing the rim only depends directly on the fine sites outside that rim. -/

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

open Magnetic.Word.Survey.History (support_mono)

def exposed (hs : K.support S ⊆ V) (F : Kernel (↥S → A) I) (T : Finset Site) :
    Kernel ((↥V → A) × (↥T → A)) I where
  mass x i := (K.block S (project hs x.1)).mean (fun z => F.mass (overwrite z x.2) i)
  nonneg x i := sum_nonneg fun z _ =>
    mul_nonneg ((K.block S (project hs x.1)).positive z).le (F.nonneg ..)
  one x := by
    simp only [Law.mean]
    rw [sum_comm]
    simp only [← mul_sum,F.one,mul_one,Law.total]

theorem outside (hc : Meet.Mixing.Interior K) (hs : K.support S ⊆ V)
    (F : Kernel (↥S → A) I) (x y : ↥V → A) (b : ↥T → A)
    (he : ∀ i : ↥V, Block.index 0 m i.val ∉ T → x i = y i) :
    (exposed hs F T).mass (x,b) = (exposed hs F T).mass (y,b) := by
  funext j
  let f := fun z : ↥S → A => F.mass (overwrite z b) j
  have hf : UniqueCFT.Report.Reads (univ.filter (fun v : ↥S => v.val ∉ T)) f := by
    intro z w h
    exact congrArg (fun u => F.mass u j)
      (overwrite_congr b fun v hv => h v (mem_filter.mpr ⟨mem_univ _,hv⟩))
  refine Law.array_local (p := fun i : ↥S => K.rule (project hs x ∘ K.address i))
    (q := fun i : ↥S => K.rule (project hs y ∘ K.address i)) hf ?_
  intro i hi
  apply congrArg K.rule
  funext z
  refine he ⟨_,hs (K.address i z).property⟩ ?_
  change Block.index 0 m (width m • i.val + z.val) ∉ T
  rw [parent hc]
  exact (mem_filter.mp hi).2

def Shows (F : Kernel (↥S → A) I) (h : T ⊆ S) (π : I → ↥T → A) :=
  ∀ z i, F.mass z i ≠ 0 → π i = project h z

theorem packed_shows (F : Kernel (↥S → A) I) (h : U ⊆ T) :
    Shows (packed F T) (h.trans subset_union_right) (fun j => project h j.2) := by
  intro z i hi
  have he : project (show T ⊆ S ∪ T from subset_union_right) z = i.2 := by
    by_contra hn
    exact hi (by simp only [packed,retain,Kernel.pair,point,ite_eq_right hn,mul_zero])
  exact congrArg (project h) he.symm

theorem revealed [Nonempty A] (hs : K.support S ⊆ V)
    {F : Kernel (↥S → A) I} {h : T ⊆ S} {π : I → ↥T → A}
    (hf : Shows F h π) (x : ↥V → A) (b : ↥T → A) (j : I) :
    (K.block T (project ((support_mono K h).trans hs) x)).mass b *
      (exposed hs F T).mass (x,b) j =
      if π j = b then (draw hs F).mass x j else 0 := by
  refine (split_block h hs x b (fun z => F.mass z j)).trans ?_
  rw [Law.mean]
  split
  · rename_i e
    refine sum_congr rfl fun z _ => congrArg (fun d => (K.block S (project hs x)).mass z * d) ?_
    split
    · rfl
    rename_i he
    symm
    by_contra hu
    exact he ((hf z j hu).symm.trans e)
  rename_i e
  refine sum_eq_zero fun z _ => mul_eq_zero.mpr (Or.inr ?_)
  split
  · rename_i he
    by_contra hu
    exact e ((hf z j hu).trans he)
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
