module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling.Coarse

/-! A high row as a signed displacement of its second endpoint. The fixed first endpoint retains its original grid index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling

open Finset

open Resample (Chart pinned Residue)
open Box (ends)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

variable {S : Finset (Fin f)}

def left (n : ℕ) (S : Finset (Fin f)) : ↥S ↪ Tag f n :=
  ⟨fun l => .inl l.val, fun _ _ he => Subtype.ext (Sum.inl.inj he)⟩

def fine (A : Layout B f) (S : Finset (Fin f)) : Chart ↥S Site where
  nodes l := Table.Smooth.box (A.c l)
  pin _ y := (y.1,y.1,0)
  read _ y := y.2.1 - y.1
  move _ y v := (y.1,y.1+v,0)
  weight l y v := A.gram l y.1 (y.1+v)

def fixed (A : Layout B f) (r : Fin n → Fin B) (S : Finset (Fin f)) (a : Tag f n) (m : Mark) :=
  if a ∈ univ.map (left n S) then 1 else A.coeff r a m

theorem left_apply (l : ↥S) : left n S l = (Sum.inl l.val : Tag f n) := rfl

theorem fine_valid (h : A.Good g W R k K ε b)
    (hs : ∀ l ∈ S, Sum.inl l ∈ D) (r : Fin n → Fin B) (ξ : Tag f n → Site) :
    (fine A S).Valid (left n S) D (pinned A K W r ξ) (A.coeff r) (fixed A r S) := by
  refine ⟨fun l => hs l l.2,fun a _ ha => funext fun _ => (ite_eq_right ha).symm,?_,?_,?_⟩
  · intro l y hy hn
    obtain ⟨hy,hξ⟩ := mem_filter.1 hy
    have hv : y ∈ fineSet (A.V l) := hy
    obtain ⟨hx,ht⟩ := mem_product.1 hv
    have hm := mem_singleton.1 (mem_product.1 ht).2
    have hxy := (h.gram l).support y.1 y.2.1 hn
    refine ⟨mem_filter.2 ⟨mem_product.2
      ⟨hx,mem_product.2 ⟨hx,mem_singleton_self _⟩⟩,hξ⟩,rfl,
      Cumulant.Model.mem_box.2 (fun c => (cell_dist hxy c).le),?_⟩
    exact Prod.ext rfl (Prod.ext (add_sub_cancel _ _) hm.symm)
  · intro l y hy hp x _ hn
    obtain ⟨hy,hξ⟩ := mem_filter.1 hy
    have hv : y ∈ fineSet (A.V l) := hy
    have hx := (mem_product.1 hv).1
    have hxy := (h.gram l).support y.1 (y.1+x) hn
    exact ⟨mem_filter.2 ⟨mem_product.2 ⟨hx,mem_product.2
      ⟨h.full l _ hx hxy,mem_singleton_self _⟩⟩,hξ⟩,hp,add_sub_cancel_left _ _⟩
  · intro l y _ _ x _
    rw [fixed,ite_eq_left (mem_map_of_mem _ (mem_univ l)),one_mul]
    rfl

def fineBases (A : Layout B f) (K W : ℕ) (r : Fin n → Fin B)
    (ξ : Tag f n → Site) (D : Finset (Tag f n)) (S : Finset (Fin f)) :=
  (fine A S).bases (left n S) (pinned A K W r ξ) D

theorem fine_diag (hz : z ∈ fineBases A K W r ξ D S) (l : ↥S) :
    (z (.inl l.val)).2 = ((z (.inl l.val)).1,0) :=
  (congrArg Prod.snd ((Chart.mem_bases.1 hz).2 l)).symm

theorem fine_reset (hz : z ∈ fineBases A K W r ξ D S) :
    (fine A S).draw (left n S) z 0 = z := by
  funext i
  by_cases hi : i ∈ univ.map (left n S)
  · obtain ⟨l,_,rfl⟩ := mem_map.1 hi
    rw [Chart.draw_at]
    exact (show (fine A S).move l (z (left n S l)) 0 = (fine A S).pin l (z (left n S l))
      from by simp [fine]).trans ((Chart.mem_bases.1 hz).2 l)
  · exact Chart.draw_away _ _ _ _ hi

theorem fine_residue (h : A.Good g W R k K ε b) (hw : 1 ≤ W)
    (r : Fin n → Fin B) (ξ : Tag f n → Site) (D : Finset (Tag f n)) (S : Finset (Fin f)) :
    Residue A K W b r ξ D (fineBases A K W r ξ D S) (fixed A r S) := by
  have hc := Resample.plain h hw r ξ D
  refine ⟨fun _ hz => (Chart.mem_bases.1 hz).1,?_,?_⟩
  · intro z hz a ha hn
    by_cases hs : a ∈ univ.map (left n S)
    · obtain ⟨l,_,rfl⟩ := mem_map.1 hs
      simp only [left_apply, Box.pack, Box.extras, fine_diag hz l, Sum.elim_inl, sub_self]
      exact mem_product.2 ⟨Cumulant.Model.mem_box.2 (by simp),mem_singleton_self _⟩
    · rw [fixed,ite_eq_right hs] at hn
      exact hc.support z (Chart.mem_bases.1 hz).1 a ha hn
  · intro z hz a ha
    by_cases hs : a ∈ univ.map (left n S)
    · rw [fixed,ite_eq_left hs,abs_one]
      obtain ⟨l,_,rfl⟩ := mem_map.1 hs
      simp only [left_apply, Box.pack, Box.envelope, fine_diag hz l, Sum.elim_inl,
        sub_self, ite_true]
      have hb : 0 ≤ b := zero_le_one.trans h.shift.one_le
      exact le_add_of_nonneg_right (by positivity)
    · rw [fixed,ite_eq_right hs]
      exact hc.price z (Chart.mem_bases.1 hz).1 a ha

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling
end
