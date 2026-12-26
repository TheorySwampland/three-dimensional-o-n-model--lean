module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling.Single

/-! A simultaneous high-order insertion in the second endpoints, with one slab per selected label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling

open Finset

open Resample (Chart pinned Residue)
open Box (ends)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {l d J u : ℕ} {C Y X s : ℝ} {v : Normal}

variable {S : Finset (Fin f)}

def center (z : Tag f n → Mark) (v : Normal) {S : Finset (Fin f)} (t : ↥S) :=
  v.ht (z (left n S t)).1

def singleCost (A : Layout B f) (k : ℕ) (b : ℝ) (t : Fin f) :=
  (1 + (2+b)*b) * (Source.gain * A.c t / A.w (A.l t)) ^ k

def singleBonus (A : Layout B f) (l d k m : ℕ) (b : ℝ) (S : Finset (Fin f)) :=
  (l:ℝ)^(5*(2*m)) * Fee.gain l d ((1 + (2+b)*b)^#S) (∏ t : ↥S, singleCost A k b t)

theorem single_offer (h : A.Good g W R k K ε b) (hr : IsReflectionPositiveState ν.toMeasure)
    (hg : 1 ≤ g) (hρ : 2*⌊(W:ℝ)/(l:ℝ)^20⌋₊ ≤ g)
    (hs : ∀ t ∈ S, Sum.inl t ∈ D) (hne : S.Nonempty)
    (ht : ∀ t ∈ S, t ∉ A.T) (hk : 1 ≤ k) (hv : Cumulant.Model.IsFace v)
    (hsize : ∀ t ∈ S, Source.gain * A.c t ≤ (A.w (A.l t):ℝ))
    (hz : z ∈ fineBases A K W r ξ D S)
    (hc : Clear (single n (S := S)) (ends D) (singles n S)
      (rear A r z) v (center z v) (center z v) (fun t => A.w (A.l t)) ⌊(W:ℝ)/(l:ℝ)^20⌋₊)
    (hx : singleBonus A l d k #D b S ≤ X) :
    Nonempty (Test.Reverse A g W l d r D (fine A S) (left n S) (singles n S) X z) := by
  let x := fun t : ↥S => (z (left n S t)).1
  let w := fun t : ↥S => A.w (A.l t)
  have hhigh : ∀ t : ↥S, High (A.u t) (A.c t) k ((2+b)*b) (A.gram t) :=
    fun t => h.high (ht _ t.2)
  let rule := Sheet.fineRule hhigh x w
  let M := Sheet.fine hhigh x w
  let o := zero rule (fun t => Cumulant.Model.mem_box.2 (by simp))
  refine ⟨⟨rule,M,o,single n,v,center z v,center z v,(1+(2+b)*b)^#S,rfl,fun _ => rfl,
    fine_reset hz,?_,?_,?_⟩⟩
  · have h₀ := (Resample.pinned_mem.1 (Chart.mem_bases.1 hz).1).1
    have hc' : Clear (single n (S := S)) (ends D) (singles n S)
        (rear A r z) v (center z v) (center z v) M.gap ⌊(W:ℝ)/(l:ℝ)^20⌋₊ := hc
    refine hc'.plan hr ?_ ?_ ?_ ?_ single_disjoint ?_ (fun _ ha => mem_singles.1 ha)
      (fun y => single_move hz y.val) (fun y a _ => single_fixed y.val a) ?_
      hg (fun a ha => rear_gap h h₀ a (mem_sdiff.1 ha).1) hv (fun _ => hk)
      (fun t => hsize _ t.2) (fun t => hg.trans (h.layers.depth (A.l t)).1)
      (fun t => hρ.trans (h.layers.depth (A.l t)).1) (fun _ _ hh => hh) ?_
    · exact congrArg (rear A r) (fine_reset hz)
    · exact hne.map
    · intro a ha
      obtain ⟨t,ht⟩ := mem_singles.1 ha
      rw [mem_singleton.1 ht]
      exact mem_over.2 (hs t t.2)
    · intro a ha
      obtain ⟨t,ht⟩ := mem_singles.1 ha
      rw [mem_singleton.1 ht]
      simp [Box.mem_front,left_apply,Box.no_shift h₀]
    · exact fun t => .inl ⟨fun _ ha => mem_singles.2 ⟨t,ha⟩,_,rfl⟩
    · have hr' (t) (hh : t ∈ S) : A.c t + ⌊(W:ℝ)/(l:ℝ)^20⌋₊ ≤ A.w (A.l t) := by
        have he := hsize t hh
        unfold Source.gain at he
        have hc₂ : 2*A.c t ≤ A.w (A.l t) := by
          exact_mod_cast (show (2:ℝ)*A.c t ≤ A.w (A.l t) from by linarith [Nat.cast_nonneg (α := ℝ) (A.c t)])
        have := (h.layers.depth (A.l t)).1
        omega
      intro y
      exact single_plane h hz hs ht (by omega) hr' y.val (Fintype.mem_piFinset.1 y.property)
    · intro t a ha j hj hne
      exact (hne ((mem_singleton.1 ha).trans (mem_singleton.1 hj).symm)).elim
  · unfold Bundle.mass
    have he : (1 + (2+b)*b)^#S = ∏ _t : ↥S, (1 + (2+b)*b) := by simp
    rw [he]
    exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) fun t _ =>
      ((hhigh t).cancels (x t)).mass
  · simpa only [Bundle.bonus,Insert.price,rule,Sheet.fineRule,one_mul,singleBonus,
      singleCost,w] using hx

theorem single_selected (hs : Rough.Scales g W R s) (h : A.Good g W R k K ε b)
    (he : 0 ≤ ε) (hr : IsReflectionPositiveState ν.toMeasure)
    (hI : Block.Input i j ν l W g C Y) (hS : Fee.Input i j ν l J W Y)
    (hj : Merge.Levels ((l:ℝ)^20) (W:ℝ) J)
    (hn : 1 ≤ l) (hd : 4 * #D ≤ d) (hd' : d ≤ l) (hρ : 2*⌊(W:ℝ)/(l:ℝ)^20⌋₊ ≤ g)
    (ht : ∀ t ∈ S, Sum.inl t ∈ D) (hne : S.Nonempty)
    (ho : ∀ t ∈ S, t ∉ A.T) (hk : 1 ≤ k) (hv : Cumulant.Model.IsFace v)
    (hsize : ∀ t ∈ S, Source.gain * A.c t ≤ (A.w (A.l t):ℝ))
    (hc : ∀ z ∈ fineBases A K W r ξ D S, (∏ a ∈ D, fixed A r S a (z a)) ≠ 0 →
      Clear (single n (S := S)) (ends D) (singles n S)
        (rear A r z) v (center z v) (center z v) (fun t => A.w (A.l t)) ⌊(W:ℝ)/(l:ℝ)^20⌋₊)
    (hx₀ : 0 ≤ X) (hx : singleBonus A l d k #D b S ≤ X) :
    |Resample.slice A i j ν R K W r D ξ| ≤ X * Test.charge i j ν R l W C Y b s ε #D ^ #D := by
  exact Test.of_paid hs h he hx₀ (fine_valid h ht r ξ) (fine_residue h hs.w_one r ξ D S)
    fun _ _ hsub hf hvol => Test.reverse_paid hf hr hI hS hj hn hd hd' hx₀
      fun z hz => single_offer h hr hs.g_one hρ ht hne ho hk hv hsize (hsub hz)
        (hc z (hsub hz) (hvol z hz)) hx

theorem single_zero (h : A.Good g W R k K ε b) (hk : 1 ≤ k)
    {t : Fin f} (ht : Sum.inl t ∈ D) (ho : t ∉ A.T) (hc : A.c t = 1) :
    Resample.slice A i j ν R K W r D ξ = 0 := by
  have he := h.high ho
  rw [hc] at he
  apply sum_eq_zero
  intro z _
  rw [prod_eq_zero ht (show A.coeff r (Sum.inl t) (z (Sum.inl t)) = 0 from
    he.zero_of_one hk _ _),zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling
end
