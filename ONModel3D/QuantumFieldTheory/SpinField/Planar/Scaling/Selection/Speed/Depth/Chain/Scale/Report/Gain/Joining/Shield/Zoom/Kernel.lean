module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Private

/-! Once the bottom letters are prescribed, all surviving rows form a
strictly ordered private chain. Its expectation is local to any
closed subtree containing the observed coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open MeasureTheory StatisticalMechanics Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Frontier (Ordered)
open Frontier.Letter.Physical
open Frontier.Letter.Physical.TreeLaw (pack unpack data term)
attribute [local instance 2000] indexDecidable stopDecidable TreeLaw.nodeDecidable

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ} {L : Experiment.Layout m}
    {A S : Finset L.Index} {α β : ℝ}
    {H : Word B m → Law B} {x y : ↥L.leaf → Word B m}
    {f : (L.Index → B) → ℝ}

def kernel (L : Experiment.Layout m) (H : Word B m → Law B) :
    Ordered ↥L.nodes (fun _ => B) (↥L.leaf → Word B m) where
  level i := i.val.1
  kernel i x z := H (data (pack x z) i)
  earlier := by
    rintro ⟨⟨_|i,v⟩,hv⟩ x z z' he
    · rfl
    exact congrArg H (funext fun d =>
      he ⟨(i,L.down i v d),L.closed i v hv d⟩ (Nat.lt_succ_self _))

def rows (L : Experiment.Layout m) (S : Finset L.Index) :=
  univ.filter fun i : ↥L.nodes => Sum.inr i ∈ S

theorem closed (h : Closed (L := L) S) : (kernel L H).Closed (rows L S) := by
  rintro x ⟨⟨_|i,v⟩,hv⟩ hi z z' he
  · rfl
  refine congrArg H (funext fun d => he ⟨(i,L.down i v d),L.closed i v hv d⟩ ?_)
  exact mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp hi).2 d⟩

variable [Nonempty B]

def integrate (H : Word B m → Law B) (f : (L.Index → B) → ℝ) (x : ↥L.leaf → Word B m) :=
  ((kernel L H).law x).mean (fun z => f (pack x z))

theorem range_integrate (hf : ∀ y, f y ∈ Set.Icc α β) :
    integrate H f x ∈ Set.Icc α β := by
  let q := (kernel L H).law x
  exact ⟨(q.mean_const α).symm.le.trans (q.mean_mono fun i => (hf (pack x i)).1),
    (q.mean_mono fun i => (hf (pack x i)).2).trans_eq (q.mean_const β)⟩

theorem depends (h : Closed (L := L) S) (hf : Ordered.Uses S f)
    (he : ∀ z d, Sum.inl (z,d) ∈ S → x z d = y z d) :
    integrate H f x = integrate H f y := by
  have hu (u v : ↥L.leaf → Word B m) (hu : ∀ z d, Sum.inl (z,d) ∈ S → u z d = v z d)
      (z z' : ↥L.nodes → B) (hz : ∀ i ∈ rows L S, z i = z' i) :
      ∀ i ∈ S, pack u z i = pack v z' i := by
    rintro (⟨a,d⟩|i) hi
    · exact hu a d hi
    exact hz i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have hk : ∀ i ∈ rows L S, (kernel L H).kernel i x = (kernel L H).kernel i y := by
    intro i hi
    exact funext fun z => congrArg H (funext fun d =>
      hu x y he z z (fun _ _ => rfl) _ (h i (mem_filter.mp hi).2 d))
  unfold integrate
  refine ((closed h).local_mean hk ?_).trans ?_
  · intro z z' hz
    exact hf _ _ (hu x x (fun _ _ _ => rfl) z z' hz)
  exact congrArg (fun g => ((kernel L H).law y).mean g)
    (funext fun z => hf _ _ (hu x y he z z (fun _ _ => rfl)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
