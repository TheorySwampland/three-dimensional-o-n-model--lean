module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Stage

/-! Keep a deterministic part of a fine configuration alongside a private record. -/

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

section

variable {Ω E : Type} [Fintype E]

def point (u : Ω → I) : Kernel Ω I where
  mass x i := if u x = i then 1 else 0
  nonneg x i := by split <;> simp
  one x := by simp

def retain (F : Kernel Ω I) (u : Ω → E) := F.pair (point u)

theorem retain_sum (F : Kernel Ω I) (u : Ω → E) (x : Ω) (f : I × E → ℝ) :
    ∑ j, (retain F u).mass x j * f j = ∑ i, F.mass x i * f (i,u x) := by
  simp only [retain,Kernel.pair,point,Fintype.sum_prod_type,mul_ite,ite_mul,mul_one,
    mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true]

end

omit [Fintype A] in
theorem post_map {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    (u : I → J)
    (h : ∀ x : Site → A, ∀ f : J → ℝ,
      ∑ j, G.mass (fun v => x v.val) j * f j =
      ∑ i, F.mass (fun v => x v.val) i * f (u i)) :
    Post F G := by
  refine ⟨point u,fun x j => ?_⟩
  simpa only [point,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    using h x (fun z => if z = j then 1 else 0)

def packed (F : Kernel (↥S → A) I) (T : Finset Site) :
    Kernel (↥(S ∪ T) → A) (I × (↥T → A)) :=
  retain (F.along (project subset_union_left)) (project subset_union_right)

theorem forget (F : Kernel (↥S → A) I) (T : Finset Site) :
    Post (packed F T) F := by
  apply post_map Prod.fst
  intro x f
  rw [packed,retain_sum]
  rfl

def draw (hs : K.support S ⊆ T) (F : Kernel (↥S → A) I) :=
  (advance K F).along (project hs)

theorem draw_sum (hs : K.support S ⊆ T) (F : Kernel (↥S → A) I)
    (x : ↥T → A) (f : I → ℝ) :
    ∑ i, (draw hs F).mass x i * f i =
      (K.block S (project hs x)).mean (fun z => ∑ i, F.mass z i * f i) := by
  simp only [draw,Kernel.along,Function.comp_apply,advance,Law.mean,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
