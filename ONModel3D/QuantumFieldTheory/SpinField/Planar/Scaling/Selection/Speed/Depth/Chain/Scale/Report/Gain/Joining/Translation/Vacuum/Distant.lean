module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Exclusion

/-! Act on the occupied parent support exactly once. Outside the enlarged mark the coarse activities are those computed without any marked input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

open Joining.Precision.Partition (free)
open Shield.Frontier.Letter (Attached)

variable {I X : Type} {Y A : Type*} [CommRing A] [Algebra ℂ A]
    {G : Gas I} {H : Gas X} {P : I → Finset X} {S : Finset I}
    {U : I → Finset Y} {N : Y → Finset Y} {m rank : I → ℕ} {B : ℝ} {a : I → ℂ}

def available (H : Gas X) (P : I → Finset X) (S : Finset I) (M : Finset X) :=
  S.filter fun i => H.Apart (P i) M

def enlarged (P : I → Finset X) (M : Finset X) (b : Finset (Atom I)) :=
  M ∪ b.biUnion (region P)

theorem outside_eq (hn : ∀ i ∈ S, (P i).Nonempty)
    (G : Gas I) (H : Gas X) (rank : I → ℕ) (a : I → ℂ) (V : I → A)
    (M : Finset X) (b : Finset (Atom I)) :
    (blocks (touch H (region P))).partition (activity G rank S a V)
      (pieces (touch H (region P)) (free (edges H (region P) (atoms G S))
        (hits H (region P) (atoms G S) M) (atoms G S) b)) =
    (blocks H).partition (Vacuum.coarse H P G S rank a V)
      (distant H (parents H P G S) (enlarged P M b)) := by
  have hh := region_nonempty (G := G) hn
  rw [pieces_free hh]
  exact (project_support H _ _ hh).fold_over _ _

def selected (G : Gas I) (H : Gas X) (P : I → Finset X) (S : Finset I) (M : Finset X) :=
  (atoms G S).powerset.filter
    (Attached (edges H (region P) (atoms G S)) (hits H (region P) (atoms G S) M))

theorem Local.distant (h : Local G S U N m B a) (hr : Set.InjOn rank ↑S)
    (hp : ∀ i j, G.clash i j → ¬ H.Apart (P i) (P j))
    (V : I → A) (M : Finset X) {D : Finset I} (hd : D ⊆ S) (he : available H P S M ⊆ D) :
    G.partition V D = G.partition a S •
      ∑ b ∈ selected G H P S M,
        activity G rank S a (suppress D V) b *
          (blocks H).partition (Vacuum.coarse H P G S rank a V)
            (Vacuum.distant H (parents H P G S) (enlarged P M b)) := by
  have hn (i : I) (_ : i ∈ S) : (P i).Nonempty := by
    by_contra he
    exact hp i i (G.self _) (fun j hj => (he ⟨j,hj⟩).elim)
  have hl (i : I) (hi : i ∈ S) (hiD : i ∉ D) :
      Sum.inl i ∈ hits H (region P) (atoms G S) M :=
    mem_filter.mpr ⟨inl_mem_disjSum.mpr hi,fun hh => hiD (he (mem_filter.mpr ⟨hi,hh⟩))⟩
  have hu := h.marked hr hd (tracks hp)
    (edge_hit (region_nonempty hn)) hl V
  rw [hu]
  exact congrArg (G.partition a S • ·) (sum_congr rfl fun b _ =>
    congrArg (_ * ·) (outside_eq hn G H rank a V M b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
