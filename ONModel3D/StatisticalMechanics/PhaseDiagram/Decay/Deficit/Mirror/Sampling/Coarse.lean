module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test.Second

/-! The common translation index as the independent choice of a retained coarse label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling

open Finset

open Resample (Chart pinned Residue)
open Box (ends)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

variable {S : Finset (Fin n)}

def right (f : ℕ) (S : Finset (Fin n)) : ↥S ↪ Tag f n :=
  ⟨fun l => .inr l.val, fun _ _ he => Subtype.ext (Sum.inr.inj he)⟩

def coarse (A : Layout B f) (K : ℕ) (S : Finset (Fin n)) : Chart ↥S ℤ where
  nodes _ := Insert.shifts K
  pin _ y := (y.1,y.2.1,0)
  read _ y := y.2.2
  move _ y m := (y.1,y.2.1,m)
  weight _ _ := A.a

theorem right_apply (l : ↥S) :
    right f S l = (Sum.inr l.val : Tag f n) := rfl

theorem coarse_valid (h : A.Good g W R k K ε b)
    (hs : ∀ l ∈ S, Sum.inr l ∈ D) (r : Fin n → Fin B) (ξ : Tag f n → Site) :
    (coarse A K S).Valid (right f S) D (pinned A K W r ξ) (A.coeff r) (A.coeff r) := by
  refine ⟨fun l => hs l l.2,fun _ _ _ => rfl,?_,?_,?_⟩
  · intro l y hy _
    obtain ⟨hy,hξ⟩ := mem_filter.1 hy
    have hv : y ∈ coarseSet K (A.S (r l)) := hy
    obtain ⟨hx,ht⟩ := mem_product.1 hv
    obtain ⟨hy,hm⟩ := mem_product.1 ht
    exact ⟨mem_filter.2 ⟨mem_product.2
      ⟨hx,mem_product.2 ⟨hy,show (0:ℤ) ∈ Icc (-(K:ℤ)) K from mem_Icc.2 (by omega)⟩⟩,hξ⟩,rfl,hm,rfl⟩
  · intro l y hy hp x hx _
    obtain ⟨hy,hξ⟩ := mem_filter.1 hy
    have hv : y ∈ coarseSet K (A.S (r l)) := hy
    exact ⟨mem_filter.2 ⟨mem_product.2 ⟨(mem_product.1 hv).1,mem_product.2
      ⟨(mem_product.1 (mem_product.1 hv).2).1,hx⟩⟩,hξ⟩,hp,rfl⟩
  · intro l y _ hp x _
    have hz : (0:ℤ) = y.2.2 := congrArg (fun m : Mark => m.2.2) hp
    change A.E (r l) y.1 y.2.1 * A.a x =
      A.E (r l) y.1 y.2.1 * A.a y.2.2 * A.a x
    rw [← hz,h.shift.zero,mul_one]

def coarseBases (A : Layout B f) (K W : ℕ) (r : Fin n → Fin B)
    (ξ : Tag f n → Site) (D : Finset (Tag f n)) (S : Finset (Fin n)) :=
  (coarse A K S).bases (right f S) (pinned A K W r ξ) D

theorem coarse_residue (h : A.Good g W R k K ε b) (hw : 1 ≤ W)
    (r : Fin n → Fin B) (ξ : Tag f n → Site) (D : Finset (Tag f n)) (S : Finset (Fin n)) :
    Residue A K W b r ξ D (coarseBases A K W r ξ D S) (A.coeff r) := by
  have hc := Resample.plain h hw r ξ D
  exact ⟨fun _ hz => (Chart.mem_bases.1 hz).1,fun z hz => hc.support z (Chart.mem_bases.1 hz).1,
    fun z hz => hc.price z (Chart.mem_bases.1 hz).1⟩

theorem coarse_shift (hz : z ∈ coarseBases A K W r ξ D S) (l : ↥S) :
    (z (.inr l.val)).2.2 = 0 :=
  (congrArg (fun m : Mark => m.2.2) ((Chart.mem_bases.1 hz).2 l)).symm

theorem coarse_reset (hz : z ∈ coarseBases A K W r ξ D S) :
    (coarse A K S).draw (right f S) z 0 = z := by
  funext i
  by_cases hi : i ∈ univ.map (right f S)
  · obtain ⟨l,_,rfl⟩ := mem_map.1 hi
    rw [Chart.draw_at]
    exact (Chart.mem_bases.1 hz).2 l
  · exact Chart.draw_away _ _ _ _ hi

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling
end
