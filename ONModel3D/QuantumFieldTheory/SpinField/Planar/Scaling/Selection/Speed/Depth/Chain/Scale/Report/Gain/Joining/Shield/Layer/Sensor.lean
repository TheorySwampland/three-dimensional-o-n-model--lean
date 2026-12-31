module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Word

/-! The actual incidence board on a restarted layout. A sensor
reads exactly its assigned spin cell. The other vertices read
one projected letter from each daughter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}

abbrev Pixel (L : Layout m) := ↥L.leaf × ↥(box m)
abbrev Sensor (L : Layout m) := Pixel L → Finset Site

namespace Sensor

variable {σ : Sensor L}

def signal (b : U → B) : ∀ i : L.Index, L.letter B U i → B
  | .inl _, x => x
  | .inr _, x => b x

def pins (σ : Sensor L) : L.Index → Finset Site
  | .inl p => σ p
  | .inr _ => ∅

def children (L : Layout m) : L.Index → Finset L.Index
  | .inl _ => ∅
  | .inr z => univ.image (daughter L z)

def board (σ : Sensor L) (b : U → B) : Board L.region (L.letter B U) where
  letter i u v := signal b i u = signal b i v
  equiv _ := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  child i j := j ∈ children L i
  raw i j := j.val ∈ pins σ i

theorem signal_eq (b : U → B) (x : L.State B U) (i : L.Index) :
    signal b i (x i) = extract b x i := by cases i <;> rfl

theorem label :
    (board σ b).label i x y ↔ extract b x.2 i = extract b y.2 i := by
  cases i <;> exact Iff.rfl

theorem feed_eq (h : (board σ b).Inputs (.inr z) x y) : feed b x.2 z = feed b y.2 z :=
  funext fun d => label.mp (h.letters _ (mem_image.mpr ⟨d,mem_univ _,rfl⟩))

theorem inputs (h : feed b x.2 z = feed b y.2 z) : (board σ b).Inputs (.inr z) x y := by
  refine ⟨fun j hj => ?_,fun k hk => (notMem_empty _ hk).elim⟩
  obtain ⟨d,_,rfl⟩ := mem_image.mp hj
  exact label.mpr (congrFun h d)

def parent (b : U → B) (z : ↥L.nodes) (x : L.State B U) : Word B m × U :=
  (feed b x z,x (.inr z))

theorem cell :
    (board σ b).Cell (.inr z) x y ↔ parent b z x.2 = parent b z y.2 :=
  ⟨fun h => Prod.ext (feed_eq h.toInputs) h.atom,
    fun h => ⟨inputs (congrArg Prod.fst h),congrArg Prod.snd h⟩⟩

theorem pixel {p : Pixel L} :
    (board σ b).Cell (.inl p) x y ↔
      (∀ j : ↥L.region, j.val ∈ σ p → x.1 j = y.1 j) ∧ x.2 (.inl p) = y.2 (.inl p) :=
  ⟨fun h => ⟨h.raw,h.atom⟩,fun h => ⟨⟨fun _ he => (notMem_empty _ he).elim,h.1⟩,h.2⟩⟩

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
