module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Taken

/-! The readings of the open chain at separate points: the first moment, one half of the
antisymmetric difference and one order of the third moment, in terms of the words with
residues. The ordinary labels are taken at double labels of the other sign only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a b x y z : Space} {r ε : ℝ} {L : ℕ}

/-- The two-point function of the residues. -/
def link (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (ε : ℝ) (R : ℕ)
    (p q : Space) : ℝ := read i j ν (taken true L ε p ++ taken false L ε q) R

/-- The two-point function of the double labels. -/
def bare (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (p q : Space) : ℝ := read i j ν [.pole true p,.pole false q] R

/-- A double label against two residues. -/
def fork (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (ε : ℝ) (R : ℕ)
    (p q q' : Space) : ℝ := read i j ν (.pole true p :: (taken false L ε q ++ taken false L ε q')) R

theorem perm_count {V W : List Piece} (h : ∀ [BEq Piece] [LawfulBEq Piece] (a : Piece),
    V.count a = W.count a) : V.Perm W := by
  classical
  exact List.perm_iff_count.mpr fun a => h a

theorem bare_comm (R : ℕ) (p q : Space) : bare i j ν R p q = bare i j ν R q p := by
  rw [bare,← read_flip]
  exact read_perm (List.Perm.swap _ _ _)

theorem fork_comm (R : ℕ) (p q q' : Space) :
    fork i j ν L ε R p q q' = fork i j ν L ε R p q' q :=
  read_perm (List.perm_append_comm.cons _)

theorem link_comm (R : ℕ) (p q : Space) : link i j ν L ε R p q = link i j ν L ε R q p := by
  rw [link,← read_flip]
  change read i j ν (taken false L ε p ++ taken true L ε q) R = _
  exact read_perm List.perm_append_comm

theorem Place.nil (hr : 0 < r) (hx : ‖x‖ + r < L) (c : Fin 0 → Space) : Place r L x c :=
  ⟨hr,fun k => k.elim0,fun k => k.elim0,hx,fun k => k.elim0⟩

theorem Place.one (hr : 0 < r) (hx : ‖x‖ + r < L) (hy : ‖y‖ + r < L) (h : Far r x y) :
    Place r L x ![y] := (Place.nil hr hx ![]).cons (Place.nil hr hy ![]) h

theorem Place.two (hr : 0 < r) (hx : ‖x‖ + r < L) (hy : ‖y‖ + r < L) (hz : ‖z‖ + r < L)
    (hxy : Far r x y) (hxz : Far r x z) (hyz : Far r y z) : Place r L x ![y,z] :=
  (Place.one hr hx hz hxz).cons (Place.one hr hy hz hyz) hxy

/-- The first moment. -/
theorem leg_one (he : Expansion i j ν) (hk : Constant i j ν) (hε : 0 < ε) (hr : 32 * ε ≤ r)
    (La : ‖a‖ + r < L) (Lb : ‖b‖ + r < L) (Lx : ‖x‖ + r < L) (hab : Far r a b) (hax : Far r a x)
    (hbx : Far r b x) : Tendsto (fun R => read i j ν [.spot true a,.spot true b,.pole false x] R -
      2 * coefficient i j ν R * (‖a - x‖⁻¹ * ‖b - x‖⁻¹)) atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  have h := two_leg (c := ![x]) (t := ![false]) (s := true) (s' := true) he hk hε hr
    (Place.one hr0 La Lx hax).far (Place.one hr0 La Lx hax).away (Place.one hr0 Lb Lx hbx).away hab
    La Lb (Place.one hr0 La Lx hax).bound
  have h1 := (both_taken hk (Place.nil hr0 Lx ![]) hε hr true true false ![]).const_mul
    (‖a - x‖⁻¹ * ‖b - x‖⁻¹)
  have h2 := h.add h1
  simp only [mul_zero,add_zero] at h2
  refine h2.congr fun R => ?_
  simp only [poleWord,List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,
    Matrix.cons_val_zero,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton,Bool.not_true,
    Bool.not_false,Bool.true_eq_false,ite_false,ite_true,and_self,read_empty]
  ring

/-- Two double labels of different sign with two ordinary labels of different sign. -/
theorem leg_pair (he : Expansion i j ν) (hk : Constant i j ν) (hx : Exclude i j ν)
    (hn : Null i j ν) (hε : 0 < ε) (hr : 64 * ε ≤ r) (La : ‖a‖ + r < L) (Lb : ‖b‖ + r < L)
    (Lx : ‖x‖ + r < L) (Ly : ‖y‖ + r < L) (hab : Far r a b) (hax : Far r a x) (hay : Far r a y)
    (hbx : Far r b x) (hby : Far r b y) (hxy : Far r x y) :
    Tendsto (fun R => read i j ν [.spot false a,.spot true b,.pole true x,.pole false y] R -
      (‖a - b‖⁻¹ * bare i j ν R x y + ‖a - x‖⁻¹ * ‖b - y‖⁻¹ * link i j ν L ε R x y))
        atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  have ha := Place.two hr0 La Lx Ly hax hay hxy
  have hx1 := Place.one hr0 Lx Ly hxy
  have hy1 := Place.one hr0 Ly Lx hxy.symm
  have h := two_leg (c := ![x,y]) (t := ![true,false]) (s := false) (s' := true) he hk hε
    (by linarith) ha.far ha.away (Place.two hr0 Lb Lx Ly hbx hby hxy).away hab La Lb ha.bound
  have h00 := (both_taken hk hx1 hε (by linarith) false true true ![false]).const_mul
    (‖a - x‖⁻¹ * ‖b - x‖⁻¹)
  have h11 := (both_taken hk hy1 hε (by linarith) false true false ![true]).const_mul
    (‖a - y‖⁻¹ * ‖b - y‖⁻¹)
  have h10 := (same_taken hx (Place.nil hr0 Ly ![]) (Place.nil hr0 Lx ![]) hxy.symm
    (e := 4 * ε) (e' := 16 * ε) (by linarith) (by linarith) (by linarith) (by linarith) false true
    true ![]).const_mul (‖a - y‖⁻¹ * ‖b - x‖⁻¹)
  have h01 := (change_taken hn (Place.nil hr0 Lx ![]) (Place.nil hr0 Ly ![]) hxy
    (e := 4 * ε) (e' := 16 * ε) (by linarith) (by linarith) (by linarith) (by linarith) hε
    (by linarith) false true true false ![]).const_mul (‖a - x‖⁻¹ * ‖b - y‖⁻¹)
  have h2 := (((h.add h00).add h11).add h10).add h01
  simp only [mul_zero,add_zero] at h2
  refine h2.congr fun R => ?_
  have e00 : read i j ν (.well true L (16 * ε) y :: .well false L (4 * ε) y ::
      [.pole true x,.pole false y]) R = read i j ν (.well true L (16 * ε) y ::
        .well false L (4 * ε) y :: .pole false y :: [.pole true x]) R :=
    read_perm (((List.Perm.swap _ _ _).cons _).cons _)
  have e10 : read i j ν (.well true L (16 * ε) x :: .well false L (4 * ε) y ::
      [.pole true x,.pole false y]) R = read i j ν (.well false L (4 * ε) y :: .pole false y ::
        .well true L (16 * ε) x :: .pole true x :: []) R :=
    read_perm (perm_count fun a => by simp only [List.count_cons,List.count_nil]; ring)
  have e01 : read i j ν (.well true L (16 * ε) y :: .well false L (4 * ε) x ::
      [.pole true x,.pole false y]) R = read i j ν (.well false L (4 * ε) x :: .pole true x ::
        .well true L (16 * ε) y :: .pole false y :: []) R :=
    read_perm (perm_count fun a => by simp only [List.count_cons,List.count_nil]; ring)
  simp only [poleWord,List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,
    Matrix.cons_val_zero,Matrix.cons_val_one,Fin.sum_univ_two,Fin.succ_zero_eq_one,Bool.not_true,
    Bool.not_false,ite_true,and_false,false_and,reduceCtorEq,ite_false,e00,e10,e01,link,bare,taken,
    List.cons_append,List.nil_append]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
