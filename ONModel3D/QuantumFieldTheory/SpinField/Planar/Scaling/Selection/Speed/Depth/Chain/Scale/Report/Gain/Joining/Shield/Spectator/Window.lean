module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! Translate one true magnetic observation into the local coordinates of its unique selected layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open scoped Topology Classical
open Network.Eliminate (low)
variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)

open QFTInfra.Foundation (Point)
open Stress (position)
open Network.Mobius.Table (position_sub)
variable {O : Set (Point 2)} {p : Option (Chain s)}

def basePoint (T : ℝ) (x : Data s) (a : Option (Branch s)) :=
  a.elim (0 : Site) (anchor T x)

def view (V : Observable) (p : Option (Chain s)) (T : ℝ) (x : Data s)
    (a : Option (Branch s)) : Observable :=
  if target p = a then V ∘ StatisticalMechanics.shift (-basePoint T x a) else fun _ => 1

def domain (O : Set (Point 2)) (p : Option (Chain s)) (T : ℝ) (x : Data s)
    (a : Option (Branch s)) : Set Site :=
  if target p = a then (fun v => -basePoint T x a + v) '' (position (spacing T) ⁻¹' O) else ∅

def install (h : Fits R T A B x) (g : Place R A B x p O) (V : Observable)
    (hm : Measurable V) (hb : ∀ σ, |V σ| ≤ 1)
    (hl : DependsOn V (position (spacing T) ⁻¹' O)) : Layer R T A B x where
  read := view V p T x
  supports := domain O p T x
  measured i := by
    unfold view
    split
    · exact hm.comp (continuous_shift _).measurable
    exact measurable_const
  unit i σ := by
    unfold view
    split
    · exact hb _
    exact abs_one.le
  localizes i := by
    by_cases hi : target p = i
    · rw [view,domain,ite_eq_left hi,ite_eq_left hi]
      exact fun _ _ he => hl fun v hv => he _ ⟨v,hv,rfl⟩
    rw [view,ite_eq_right hi]
    exact fun _ _ _ => rfl
  inside i := by
    unfold domain
    split
    · rename_i hi
      rintro _ ⟨v,hv,rfl⟩
      exact in_parent h g hi hv
    exact Set.empty_subset _
  clear i j hj := by
    unfold domain
    split
    · rename_i hi
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨v,hv,rfl⟩ hy
      have ht : j ∈ Forest.children A B x univ (target p) := by rw [hi]; exact hj
      apply off_child h g ht hv
      obtain ⟨d,hd,he⟩ := Finset.mem_map.mp
        (show -anchor T x i + v ∈ move (offset T x i j) (box (exitAt R T B x j-1)) from hy)
      change anchor T x j - anchor T x i + d = -anchor T x i + v at he
      rw [sub_eq_neg_add,add_assoc] at he
      exact Finset.mem_map.mpr ⟨d,hd,add_left_cancel he⟩
    exact Set.disjoint_empty _ |>.symm
  outside i hi := by
    unfold domain
    split
    · rename_i he
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨v,hv,rfl⟩ hy
      have ht : i ∈ Forest.children A B x univ (target p) := by rw [he]; exact hi
      apply off_child h g ht hv
      change - (0:Site) + v ∈ _ at hy
      rw [neg_zero,zero_add] at hy
      exact hy
    exact Set.disjoint_empty _ |>.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
