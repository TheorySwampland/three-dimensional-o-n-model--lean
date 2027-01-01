module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Prepared

/-! Exact disjoint partition of each grid by open child cubes and their remaining region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {hA : 1 ≤ F.protect} {hq : q < 1/2} {U : Values n (J → Mass F q)}
    {e : ℝ} {f g : (Site → J) → Jet ℂ n} {x y : Values n (Mass F u)}
    {C : Layout F q u X.card}

open Recovery.Local (Window Margin)
open Recovery.Local.Grid (selected mem_selected)
open Flow.Slot (scale Room)
open Filter
variable {Q : Probes n F q} {γ : ℝ} {r : Room F q η γ}
    {H : (↥D → J) → Jet ℂ n} {p : ℕ}

open Recovery.Local (cube core core_iff mem_cube)

variable {A : Layout F u u k} {z : Fin k → Site}
    (ha : ∀ j, ‖A.center j‖ + (A.scale j).val * v ≤ v)
    (hv : 0 < v) (hu : v ≤ u)

def interior (v : ℝ) (A : Layout F u u k) (j : Fin k) :=
  Metric.ball (A.center j) ((A.scale j).val*v)

include ha in
theorem interior_subset (j : Fin k) : interior v A j ⊆ cube v := by
  intro x hx
  rw [interior,Metric.mem_ball,dist_eq_norm] at hx
  rw [mem_cube]
  linarith only [ha j,hx,norm_le_norm_sub_add x (A.center j)]

include hu in
theorem interiors (i j : Fin k) (hne : i ≠ j) :
    Disjoint (interior v A i) (interior v A j) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rw [interior,Metric.mem_ball,dist_comm,dist_eq_norm] at hx
  rw [interior,Metric.mem_ball,dist_eq_norm] at hy
  linarith only [hx,hy,A.apart i j hne,norm_sub_le_norm_sub_add_norm_sub (A.center i) x (A.center j),
    mul_le_mul_of_nonneg_left hu (A.scale i).property.le,
    mul_le_mul_of_nonneg_left hu (A.scale j).property.le]

include ha hu hv in
theorem partition_cube {G : Type} [AddCommMonoid G] (g : Site → G) {e : ℝ} (he : 0 < e) :
    ∑ i ∈ selected e (cube v), g i =
      (∑ j, ∑ i ∈ selected e (interior v A j), g i) +
        ∑ i ∈ selected e (core v A), g i := by
  let T j := selected e (interior v A j)
  have hm (j : Fin k) (i : Site) : i ∈ T j ↔ Local.Grid.point e i ∈ interior v A j :=
    mem_selected Metric.isBounded_ball he
  have hh : Set.PairwiseDisjoint (↑(univ : Finset (Fin k))) T := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp (interiors hu i j hne) ((hm i x).mp hi) ((hm j x).mp hj)
  have hc (i : Site) : i ∈ selected e (core v A) ↔ Local.Grid.point e i ∈ core v A :=
    mem_selected (Local.Grid.regular_core hv A).bounded he
  have hb (i : Site) : i ∈ univ.biUnion T ↔ Local.Grid.point e i ∈ ⋃ j, interior v A j := by
    simp only [mem_biUnion,mem_univ,true_and,hm,Set.mem_iUnion]
  have hd : Disjoint (univ.biUnion T) (selected e (core v A)) :=
    disjoint_left.mpr fun i hi hi' => ((hc i).mp hi').2 ((hb i).mp hi)
  have heq : selected e (cube v) = univ.biUnion T ∪ selected e (core v A) := by
    ext i
    rw [mem_selected (S := cube v) Metric.isBounded_ball he,mem_union,hb,hc]
    constructor
    · intro hi
      by_cases hr : Local.Grid.point e i ∈ ⋃ j, interior v A j
      · exact Or.inl hr
      exact Or.inr ⟨hi,hr⟩
    rintro (hi|hi)
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
      exact interior_subset ha j hj
    exact hi.1
  rw [heq,sum_union hd,sum_biUnion hh]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
