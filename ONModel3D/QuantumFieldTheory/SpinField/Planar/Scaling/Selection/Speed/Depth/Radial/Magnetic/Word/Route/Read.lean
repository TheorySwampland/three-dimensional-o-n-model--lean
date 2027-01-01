module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Region

/-! Read a new group of fine letters by exposing its retained coarse rim, then restore the output order. -/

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

variable {W : Finset Site}

def join (hw : W ⊆ T ∪ U) (x : ↥T → A) (y : ↥U → A) (v : ↥W) :=
  if e : v.val ∈ T then x ⟨v.val,e⟩ else y ⟨v.val,(mem_union.mp (hw v.property)).resolve_left e⟩

omit [Fintype A] in
theorem join_project (hw : W ⊆ T ∪ U) (ht : T ⊆ V) (hu : U ⊆ V) (hv : W ⊆ V) (x : ↥V → A) :
    join hw (project ht x) (project hu x) = project hv x := by
  funext v
  unfold join
  split <;> rfl

theorem sides (hc : Meet.Mixing.Interior K) (hs : K.support S ⊆ V) (F : Kernel (↥S → A) I)
    (ht : T ⊆ V) (hu : U ⊆ V)
    (hout : ∀ v ∈ T, Block.index 0 m v ∉ a.rim h)
    (hin : ∀ v ∈ U, Block.index 0 m v ∈ a.core) :
    Sides m a h (point (project hu)) (retain (exposed hs F (a.rim h)) (project ht ∘ Prod.fst)) := by
  constructor
  · intro x y he
    exact point_eq (restriction hu hin he)
  intro x y b he
  have h₀ : project ht x = project ht y :=
    funext fun u => he ⟨u.val,ht u.property⟩ (hout _ u.property)
  funext j
  exact congrArg₂ (· * ·) (congrFun (outside hc hs F x y b he) j.1)
    (congrFun (point_eq h₀) j.2)

set_option maxHeartbeats 1600000 in
theorem read [Nonempty A] (hc : Meet.Mixing.Interior K) (hs : K.support S ⊆ V)
    {F : Kernel (↥S → A) I} {ha : a.rim h ⊆ S} {π : I → ↥(a.rim h) → A}
    (hf : Shows F ha π) (hp : Place m B j h a)
    (ht : T ⊆ V) (hu : U ⊆ V) (hv : W ⊆ V) (hw : W ⊆ T ∪ U)
    (hout : ∀ v ∈ T, Block.index 0 m v ∉ a.rim h)
    (hin : ∀ v ∈ U, Block.index 0 m v ∈ a.core)
    (prior : Path K B j n i (retain (draw hs F) (project ht))) :
    Path K B j (n+3) i (retain (draw hs F) (project hv)) := by
  have hr := (support_mono K ha).trans hs
  have he : Reveals (draw hs F) (report hr) (exposed hs F (a.rim h)) π :=
    by
      intro x b j
      have h₁ := revealed hs hf x b j
      by_cases he : π j = b
      · rw [ite_eq_left he] at h₁ ⊢
        exact h₁
      rw [ite_eq_right he] at h₁ ⊢
      exact h₁
  obtain ⟨hbase,hinner⟩ := hp.near hc hr hu hin
  have hb := prior.support
  have h₀ := Path.post hb (he.retain_more (project ht)).post prior
  have h₁ := Path.read hr _ hb (hp.room hb.2) (sides hc hs F ht hu hout hin) hbase hinner h₀
  exact Path.post hb
    (he.merge (project ht) (project hu) (project hv) (join hw) (join_project hw ht hu hv)) h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
