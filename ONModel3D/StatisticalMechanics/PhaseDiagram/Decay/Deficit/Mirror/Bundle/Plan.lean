module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle.Point

/-! Physical data of the signed insertions before restricting to the endpoint sets of the touched blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle

open Finset

open Finish (Pieces active mem_active subset_active)
open Price renaming coarse → cutTo

variable {ι : Type} [DecidableEq ι] {D A C H U P : Finset ι} {π : Finpartition D}

open Mirror.Insert (Rule)
open Sheet (Motion Incidence)
open Touch (Choice)
open Signed (Track)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {Λ α : Type} [Fintype Λ] [DecidableEq Λ] [DecidableEq α]
  {R : Rule Λ α} {M : Motion R} {hit : Λ → Finset ι}
  {x : Choice R → ι → Site} {o : Choice R} {v : Normal}
  {L V : Λ → ℤ} {r g : ℕ} {p : ℤ}

structure Plan (M : Motion R) (hit : Λ → Finset ι) (D A H : Finset ι)
    (x : Choice R → ι → Site) (o : Choice R) (v : Normal) (L V : Λ → ℤ) (p : ℤ) (r g : ℕ) : Prop where
  nonempty : H.Nonempty
  subset : H ⊆ D
  front : H ⊆ A
  disjoint : ∀ a b, a ≠ b → Disjoint (hit a) (hit b)
  incidence : Incidence R hit H
  cover : ∀ k ∈ H, ∃ a, k ∈ hit a
  move : ∀ z a, ∀ k ∈ hit a, x z k = x o k + M.shift a (z.val a)
  fixed : ∀ z, ∀ k ∈ D, k ∉ H → x z k = x o k
  plane : ∀ z, ∀ k ∈ D, p + r ≤ x z k 0 ∨ x z k 0 ≤ p - r
  positive : 1 ≤ g
  gap : Block.Gap (D \ H) A p g (x o)
  face : Cumulant.Model.IsFace v
  order : ∀ a, 0 < M.order a
  size : ∀ a, Source.gain * M.radius a ≤ M.gap a
  pos : ∀ a, 0 < M.gap a
  small : ∀ a, 2*r ≤ M.gap a
  range : ∀ a, ∀ z ∈ R.nodes a, M.shift a z ∈ Table.Smooth.box (M.radius a)
  interval : ∀ a, L a ≤ V a
  contain : ∀ a, ∀ k ∈ hit a, L a ≤ v.ht (x o k) ∧ v.ht (x o k) ≤ V a
  apart : ∀ a b, a ≠ b →
    V a + M.gap a + 4*r ≤ L b - M.gap b ∨ V b + M.gap b + 4*r ≤ L a - M.gap a
  other : ∀ z a, ∀ k ∈ D, k ∉ hit a →
    v.ht (x z k) + 4*r ≤ L a - M.gap a ∨ V a + M.gap a + 4*r ≤ v.ht (x z k)
  wide : ∀ a, ∀ k ∈ hit a, ∀ j ∈ hit a, k ≠ j → ¬ Cumulant.Near r (x o k) (x o j)

def run (U H : Finset ι) (x : Choice R → ι → Site) (o : Choice R) : Track ↥U (Choice R) where
  x z k := x z k
  y k := x o k
  H := cutTo H U
  origin := o
  L _ _ := []
  weight z := ∏ l, R.weight l (z.val l)

theorem Plan.active (h : Plan M hit D A H x o v L V p r g) (π : Finpartition D) :
    (core π H).Nonempty :=
  h.nonempty.mono (subset_core π h.subset)

theorem Plan.restrict (h : Plan M hit D A H x o v L V p r g) (hh : H ⊆ U) :
    Incidence R (fun a => cutTo (hit a) U) (cutTo H U) := by
  have he (a) (ha : hit a ⊆ H) : cutTo (hit a) U ⊆ cutTo H U :=
    fun _ hk => Price.mem_coarse.2 (ha (Price.mem_coarse.1 hk))
  intro a
  rcases h.incidence a with ⟨hs,k,hk⟩ | ⟨hs,⟨k,j,hk⟩,hp⟩
  · have h₁ := hh (hs (show k ∈ hit a by simp [hk]))
    exact .inl ⟨he a hs,⟨k,h₁⟩,by ext; simp [Price.mem_coarse,hk,Subtype.ext_iff]⟩
  · have h₁ := hh (hs (show k ∈ hit a by simp [hk]))
    have h₂ := hh (hs (show j ∈ hit a by simp [hk]))
    exact .inr ⟨he a hs,⟨⟨k,h₁⟩,⟨j,h₂⟩,by ext; simp [Price.mem_coarse,hk,Subtype.ext_iff]⟩,hp⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle
end
