module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Code

/-! Readings agree on every fiber of the lattice code. Degenerate
scales below the first usable wall receive value zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)

variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    {y : Data s} (hx : Fits R T A B x) (hy : Fits R T A B y)
    (hc : code R T B x = code R T B y)

theorem same_packet {i j : ℕ} (hi : i = j) (hB : 0 < B) {X : Test i} {Y : Test j}
    (he : X.val = Y.val) (n : ℕ) :
    (Wall.packet e F G (ν := ν) hB X n).val = (Wall.packet e F G (ν := ν) hB Y n).val := by
  subst j
  rw [Subtype.ext he]

include hc in
theorem same_leg (i : Leg s) :
    (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val =
      (leg hν R T (y.1 i).2.1 (y.1 i).2.2).val := by
  have h := congrArg (fun c : Code s => c.2.2.1 i) hc
  simp only [code,Prod.mk.injEq] at h
  simp only [leg,Equator.Rigid.axialUnit,h.1,h.2]

include hc in
theorem same_merge (i : Branch s) {X : Family R T B x} {Y : Family R T B y}
    (he : ∀ j, (X j).val = (Y j).val) :
    (merge hx i X).val = (merge hy i Y).val := by
  funext σ
  refine prod_congr (same_children hx hy hc (some i)) fun j _ => ?_
  rw [he j,offset,offset,same_anchor hc]

include hc in
theorem same_build (n : ℕ) (i : Branch s) :
    (build hν e F G hx n i).val = (build hν e F G hy n i).val := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | inl i => exact same_leg hν hc i
    | inr i =>
      exact same_packet e F G (congrFun (same_entry hc) (.inr i)) hx.pos
        (same_merge hx hy hc (.inr i) ih) _

include hc in
theorem same_value : value hν e F G hx = value hν e F G hy := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  refine prod_congr (same_children hx hy hc none) fun i _ => ?_
  rw [result,result,same_build hν e F G hx hy hc,same_anchor hc]

open scoped Classical in
def read (R : Spacing) (T A : ℝ) (B : ℕ) (x : Data s) : ℝ :=
  if h : Fits R T A B x then value hν e F G h else 0

theorem read_eq : read hν e F G R T A B x = value hν e F G hx := dite_eq_left hx

include hc in
theorem same_read (hv : Valid A B x) (hw : Valid A B y) :
    read hν e F G R T A B x = read hν e F G R T A B y := by
  by_cases h : Fits R T A B x
  · have h' := same_fit h hw hc
    rw [read_eq hν e F G h,read_eq hν e F G h',same_value hν e F G h h' hc]
  have h' : ¬ Fits R T A B y := fun hi => h (same_fit hi hv hc.symm)
  rw [read,read,dite_eq_right h,dite_eq_right h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
