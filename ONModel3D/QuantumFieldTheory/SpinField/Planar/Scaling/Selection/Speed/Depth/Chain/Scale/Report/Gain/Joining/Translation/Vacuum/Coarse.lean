module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Support

/-! After vacuum extraction at one scale, the parent activities are indexed by ordinary finite cell sets. Their partition is exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I X Y A : Type*} [CommRing A] [Algebra ℂ A] {G : Gas I} {H : Gas X}
    {S : Finset I} {U : I → Finset Y} {N : Y → Finset Y} {m rank : I → ℕ}
    {a : I → ℂ} {B : ℝ}

def coarse (H : Gas X) (P : I → Finset X) (G : Gas I) (S : Finset I)
    (rank : I → ℕ) (a : I → ℂ) (V : I → A) : Finset X → A :=
  Vacuum.fold (next (touch H (region P)) G S) (fun t => t.biUnion (region P))
    (activity G rank S a V)

def labels {J : Type*} (π : I → J) (s : Finset I) := s.image π

omit [Algebra ℂ A] in
theorem Projects.image {J : Type*} {H : Gas J} {π : I → J} (hp : Projects G H S π)
    (V : I → A) :
    G.partition V S = H.partition (Vacuum.fold S π V) (labels π S) :=
  hp.fold_eq V (fun _ hi => mem_image_of_mem π hi)

def parents (H : Gas X) (P : I → Finset X) (G : Gas I) (S : Finset I) :=
  labels (fun t : Finset (Atom I) => t.biUnion (region P)) (next (touch H (region P)) G S)

set_option maxHeartbeats 600000 in
theorem Local.coarse (h : Local G S U N m B a) (hr : Set.InjOn rank ↑S)
    {P : I → Finset X} (hp : ∀ i j, G.clash i j → ¬ H.Apart (P i) (P j)) (V : I → A) :
    G.partition V S = Complex.exp (value G rank a S) •
      (blocks H).partition (Vacuum.coarse H P G S rank a V) (parents H P G S) := by
  have hn (i : I) (_ : i ∈ S) : (P i).Nonempty := by
    by_contra he
    exact hp i i (G.self _) (fun j hj => (he ⟨j,hj⟩).elim)
  have ht := tracks hp
  have hp' : Projects (blocks (touch H (region P))) (blocks H)
      (next (touch H (region P)) G S) (fun t => t.biUnion (region P)) :=
    project_support H (region P) (atoms G S) (region_nonempty hn)
  rw [h.transfer hr ht,hp'.image]
  rfl

/-- An arbitrary fallback cell handles the empty label outside the occupied domain. -/
def parent (p : X → Y) (y : Y) (t : Finset X) : Finset Y :=
  if t.Nonempty then t.image p else {y}

theorem parent_nonempty (p : X → Y) (y : Y) (t : Finset X) : (parent p y t).Nonempty := by
  rw [parent]
  split
  · exact ‹t.Nonempty›.image _
  exact singleton_nonempty _

theorem parent_contact {J : Gas Y} {p : X → Y} (y : Y)
    (hp : ∀ x z, H.clash x z → J.clash (p x) (p z)) :
    ∀ s t, (blocks H).clash s t → ¬ J.Apart (parent p y s) (parent p y t) := by
  intro s t he hd
  rcases he with rfl|hn
  · obtain ⟨x,hx⟩ := parent_nonempty p y s
    exact hd x hx x hx (J.self x)
  apply hn
  intro i hi j hj hx
  rw [parent,parent,ite_eq_left (show s.Nonempty from ⟨i,hi⟩),
    ite_eq_left (show t.Nonempty from ⟨j,hj⟩)] at hd
  exact hd _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) (hp i j hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
