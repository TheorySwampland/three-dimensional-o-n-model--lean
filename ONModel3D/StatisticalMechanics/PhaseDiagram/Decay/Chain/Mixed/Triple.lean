module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Axis

/-! The well is tested against a leg near the reflected target. At a sufficiently
small radius the three sites have disjoint neighborhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L : ℕ} {p q y : Space} {a : Fin 3} {ε : ℝ} {f g h : Fin N → ℝ}

structure Triple (p y q : Space) (a : Fin 3) (L : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  py : Apart (2 * ε) p y
  pq : Apart (2 * ε) p q
  yq : Apart (2 * ε) y q
  first : 8 * ε < |p a - y a|
  last : 8 * ε < |p a - q a|
  left : ‖p‖ + 2 * ε < L
  mid : ‖y‖ + 2 * ε < L
  right : ‖q‖ + 2 * ε < L

theorem apart_small (h : p ≠ q) : ∀ᶠ ε : ℝ in 𝓝[>] 0, Apart (2 * ε) p q := by
  obtain ⟨r,hr,_,ha⟩ := exists_apart h
  filter_upwards [(eventually_lt_nhds (half_pos hr)).filter_mono nhdsWithin_le_nhds] with ε he
  refine ⟨h,fun l => (ha l).imp_right fun hl => ?_⟩
  linarith

theorem triple_small (hpy : p a ≠ y a) (hpq : p a ≠ q a) (hyq : y ≠ q)
    (hl : ‖p‖ < L) (hm : ‖y‖ < L) (hr : ‖q‖ < L) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Triple p y q a L ε := by
  have hpy' : p ≠ y := fun e => hpy (by rw [e])
  have hpq' : p ≠ q := fun e => hpq (by rw [e])
  filter_upwards [self_mem_nhdsWithin,apart_small hpy',apart_small hpq',apart_small hyq,
    (eventually_lt_nhds (half_pos (sub_pos.mpr hl))).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (half_pos (sub_pos.mpr hm))).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (half_pos (sub_pos.mpr hr))).filter_mono nhdsWithin_le_nhds]
      with ε hε h1 h2 h3 h4 h5 h6
  refine ⟨hε,h1,h2,h3,?_,?_,by linarith,by linarith,by linarith⟩
  · linarith [(h1.2 a).resolve_left hpy]
  · linarith [(h2.2 a).resolve_left hpq]

theorem Triple.free (T : Triple p y q a L ε) (b t : Bool) :
    Free p (2 * ε) [(Piece.spot t y),piece (b,false,q)] ∧
      Clear [(Piece.spot t y),piece (b,false,q)] := by
  have hv : (piece (b,false,q)).region = {q} := by cases b <;> rfl
  have hr : (piece (b,false,q)).Regular := by cases b <;> trivial
  have hy : (Piece.spot t y).region = {y} := rfl
  have hε := T.pos
  constructor
  · refine ⟨2,![y,q],⟨?_,?_⟩,?_,a,?_⟩
    · intro k l hkl
      fin_cases k <;> fin_cases l <;> first | exact T.yq | exact T.yq.symm | exact absurd rfl hkl
    · intro d hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨0,by rw [hy,Set.singleton_subset_iff]; exact Metric.mem_closedBall_self (by positivity)⟩
      · exact ⟨1,by rw [hv,Set.singleton_subset_iff]; exact Metric.mem_closedBall_self (by positivity)⟩
    · intro k
      fin_cases k
      · exact T.py
      · exact T.pq
    · intro k
      fin_cases k
      · change 4 * (2 * ε) < |p a - y a|
        linarith [T.first]
      · change 4 * (2 * ε) < |p a - q a|
        linarith [T.last]
  · refine ⟨fun d hd => ?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl
      · trivial
      · exact hr
    · simp [hv,hy,T.yq.1]

def mate (b : Bool) (g : Fin N → ℝ) (q : Space) (R : ℕ) : Label N :=
  ⟨b,-g,corner R q⟩

theorem Context.triple_plane (H : Context i j β ν) (T : Triple p y q a L ε)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1) (hh : ∑ c ∈ Finset.univ.erase i, h c ^ 2 ≤ 1)
    (b s : Bool) :
    Tendsto (fun R => defect i j ν R b (orient g s) g (shell L ε p R) (corner R p)
      [leg h (corner R y),mate b g q R]) atTop (𝓝 0) := by
  have ht (t : Bool) := H.defect_planar hg [(false,t,y),(b,false,q)] T.pos le_rfl
    (T.free b t).1 (T.free b t).2 T.left b s
  refine (combine (ht true) (ht false) (ratio i h g)).congr fun R => ?_
  symm
  refine H.axis_outer hh hg (W := [mate b g q R]) ?_ ?_ b _ _ _
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact .inr rfl
  · cases s <;> simp [orient]

theorem triple_row (b : Bool) (g h : Fin N → ℝ) (p y q : Space) (R : ℕ) :
    position ![b,false,b] ![g,h,-g] ![p,y,q] R =
      [⟨b,g,corner R p⟩,leg h (corner R y),mate b g q R] := by
  simp [position,row,List.ofFn_succ,leg,mate]

theorem triple_good (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1)
    (hh : ∑ c ∈ Finset.univ.erase i, h c ^ 2 ≤ 1) (b : Bool) :
    Admissible i ![g,h,-g] (doubles ![b,false,b]) := by
  constructor
  · intro k
    fin_cases k
    · exact hg.le
    · exact hh
    · change ∑ a ∈ Finset.univ.erase i, (-g) a ^ 2 ≤ 1
      simpa only [Pi.neg_apply,neg_sq] using hg.le
  · intro k hk
    fin_cases k
    · exact hg
    · simp [doubles] at hk
    · change ∑ a ∈ Finset.univ.erase i, (-g) a ^ 2 = 1
      simpa only [Pi.neg_apply,neg_sq] using hg

theorem Context.triple_extract (H : Context i j β ν) (T : Triple p y q a L ε)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1)
    (hh : ∑ c ∈ Finset.univ.erase i, h c ^ 2 ≤ 1) (b : Bool) :
    Tendsto (fun z : ℝ × ℕ => z.1 * mean i j ν z.2
      [leg f (corner z.2 (slide p a z.1)),⟨b,g,corner z.2 p⟩,leg h (corner z.2 y),mate b g q z.2] -
      probe i j ν z.2 f [⟨b,g,corner z.2 p⟩,leg h (corner z.2 y),mate b g q z.2] (shell L ε p z.2))
      near (𝓝 0) := by
  have h1 (k l : Fin 3) (hkl : k ≠ l) :
      8 * ε < ‖![p,y,q] k - ![p,y,q] l‖ := by
    have h2 : Apart (2 * ε) (![p,y,q] k) (![p,y,q] l) := by
      fin_cases k <;> fin_cases l <;>
        first | exact T.py | exact T.py.symm | exact T.pq | exact T.pq.symm | exact T.yq | exact T.yq.symm | exact absurd rfl hkl
    linarith [h2.dist]
  have h2 (k : Fin 3) : ‖![p,y,q] k‖ + 2 * ε < L := by
    fin_cases k <;> first | exact T.left | exact T.mid | exact T.right
  have h3 (l : Fin 3) (hl : l ≠ 0) : 8 * ε < |![p,y,q] 0 a - ![p,y,q] l a| := by
    fin_cases l <;> first | exact T.first | exact T.last | exact absurd rfl hl
  have ht := H.extract hf (triple_good hg hh b) (by cases b <;> decide) T.pos h1 h2 0 h3
  simpa only [test_eq,triple_row,shell,Matrix.cons_val_zero] using ht


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
