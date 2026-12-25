module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Word

/-! One order of the third moment: two ordinary labels and the double label in the middle
have the same sign, so they are taken at the two outer double labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a b m y z : Space} {r ε : ℝ} {L : ℕ}

theorem Place.three (hr : 0 < r) (La : ‖a‖ + r < L) (Lm : ‖m‖ + r < L) (Ly : ‖y‖ + r < L)
    (Lz : ‖z‖ + r < L) (ham : Far r a m) (hay : Far r a y) (haz : Far r a z) (hmy : Far r m y)
    (hmz : Far r m z) (hyz : Far r y z) : Place r L a ![m,y,z] :=
  (Place.two hr La Ly Lz hay haz hyz).cons (Place.two hr Lm Ly Lz hmy hmz hyz) ham

/-- The reading with the mark `m` in the middle. -/
theorem leg_triple (he : Expansion i j ν) (hk : Constant i j ν) (hx : Exclude i j ν)
    (hn : Null i j ν) (hε : 0 < ε) (hr : 64 * ε ≤ r) (La : ‖a‖ + r < L) (Lb : ‖b‖ + r < L)
    (Lm : ‖m‖ + r < L) (Ly : ‖y‖ + r < L) (Lz : ‖z‖ + r < L) (hab : Far r a b)
    (ham : Far r a m) (hay : Far r a y) (haz : Far r a z) (hbm : Far r b m) (hby : Far r b y)
    (hbz : Far r b z) (hmy : Far r m y) (hmz : Far r m z) (hyz : Far r y z) :
    Tendsto (fun R => read i j ν [.spot false a,.spot false b,.pole false m,.pole true y,
      .pole true z] R - (2 * coefficient i j ν R * (‖a - y‖⁻¹ * ‖b - y‖⁻¹ * bare i j ν R z m +
        ‖a - z‖⁻¹ * ‖b - z‖⁻¹ * bare i j ν R y m) + (‖a - y‖⁻¹ * ‖b - z‖⁻¹ +
          ‖a - z‖⁻¹ * ‖b - y‖⁻¹) * fork i j ν L ε R m y z)) atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  have h4 : 0 < 4 * ε := by linarith
  have h16 : 0 < 16 * ε := by linarith
  have ha := Place.three hr0 La Lm Ly Lz ham hay haz hmy hmz hyz
  have h := two_leg (c := ![m,y,z]) (t := ![false,true,true]) (s := false) (s' := false) he hk hε
    (by linarith) ha.far ha.away (Place.three hr0 Lb Lm Ly Lz hbm hby hbz hmy hmz hyz).away hab
    La Lb ha.bound
  have h00 := (both_taken hk (Place.two hr0 Lm Ly Lz hmy hmz hyz) hε (by linarith) false false false
    ![true,true]).const_mul (‖a - m‖⁻¹ * ‖b - m‖⁻¹)
  have h11 := (both_taken hk (Place.two hr0 Ly Lm Lz hmy.symm hyz hmz) hε (by linarith) false false
    true ![false,true]).const_mul (‖a - y‖⁻¹ * ‖b - y‖⁻¹)
  have h22 := (both_taken hk (Place.two hr0 Lz Lm Ly hmz.symm hyz.symm hmy) hε (by linarith) false
    false true ![false,true]).const_mul (‖a - z‖⁻¹ * ‖b - z‖⁻¹)
  have myz := Place.one hr0 Lm Lz hmz
  have mzy := Place.one hr0 Lm Ly hmy
  have yz := Place.one hr0 Ly Lz hyz
  have zy := Place.one hr0 Lz Ly hyz.symm
  have ym := Place.one hr0 Ly Lm hmy.symm
  have zm := Place.one hr0 Lz Lm hmz.symm
  have h01 := (same_taken hx myz yz hmy h4 (by linarith) h16 (by linarith) false false true
    ![true]).const_mul (‖a - m‖⁻¹ * ‖b - y‖⁻¹)
  have h02 := (same_taken hx mzy zy hmz h4 (by linarith) h16 (by linarith) false false true
    ![true]).const_mul (‖a - m‖⁻¹ * ‖b - z‖⁻¹)
  have h10 := (same_taken hx myz yz hmy h16 (by linarith) h4 (by linarith) false false true
    ![true]).const_mul (‖a - y‖⁻¹ * ‖b - m‖⁻¹)
  have h20 := (same_taken hx mzy zy hmz h16 (by linarith) h4 (by linarith) false false true
    ![true]).const_mul (‖a - z‖⁻¹ * ‖b - m‖⁻¹)
  have h12 := (change_taken hn ym zm hyz h4 (by linarith) h16 (by linarith) hε (by linarith) false
    false true true ![false]).const_mul (‖a - y‖⁻¹ * ‖b - z‖⁻¹)
  have h21 := (change_taken hn ym zm hyz h16 (by linarith) h4 (by linarith) hε (by linarith) false
    false true true ![false]).const_mul (‖a - z‖⁻¹ * ‖b - y‖⁻¹)
  have h2 := ((((((((h.add h00).add h11).add h22).add h01).add h02).add h10).add h20).add h12).add h21
  simp only [mul_zero,add_zero] at h2
  refine h2.congr fun R => ?_
  have e (V W : List Piece) (hp : V.Perm W) : read i j ν V R = read i j ν W R := read_perm hp
  let U : List Piece := [.pole false m,.pole true y,.pole true z]
  have e11 : read i j ν (.well false L (16 * ε) y :: .well false L (4 * ε) y :: U) R = _ :=
    e _ (.well false L (16 * ε) y :: .well false L (4 * ε) y :: .pole true y ::
      [.pole false m,.pole true z]) (perm_count fun a => by simp only [U,List.count_cons]; ring)
  have e22 : read i j ν (.well false L (16 * ε) z :: .well false L (4 * ε) z :: U) R = _ :=
    e _ (.well false L (16 * ε) z :: .well false L (4 * ε) z :: .pole true z ::
      [.pole false m,.pole true y]) (perm_count fun a => by simp only [U,List.count_cons]; ring)
  have e01 : read i j ν (.well false L (16 * ε) y :: .well false L (4 * ε) m :: U) R = _ :=
    e _ (.well false L (4 * ε) m :: .pole false m :: .well false L (16 * ε) y :: .pole true y ::
      [.pole true z]) (perm_count fun a => by simp only [U,List.count_cons]; ring)
  have e02 : read i j ν (.well false L (16 * ε) z :: .well false L (4 * ε) m :: U) R = _ :=
    e _ (.well false L (4 * ε) m :: .pole false m :: .well false L (16 * ε) z :: .pole true z ::
      [.pole true y]) (perm_count fun a => by simp only [U,List.count_cons]; ring)
  have e10 : read i j ν (.well false L (16 * ε) m :: .well false L (4 * ε) y :: U) R = _ :=
    e _ (.well false L (16 * ε) m :: .pole false m :: .well false L (4 * ε) y :: .pole true y ::
      [.pole true z]) (perm_count fun a => by simp only [U,List.count_cons]; ring)
  have e20 : read i j ν (.well false L (16 * ε) m :: .well false L (4 * ε) z :: U) R = _ :=
    e _ (.well false L (16 * ε) m :: .pole false m :: .well false L (4 * ε) z :: .pole true z ::
      [.pole true y]) (perm_count fun a => by simp only [U,List.count_cons]; ring)
  have e12 : read i j ν (.well false L (16 * ε) z :: .well false L (4 * ε) y :: U) R = _ :=
    e _ (.well false L (4 * ε) y :: .pole true y :: .well false L (16 * ε) z :: .pole true z ::
      [.pole false m]) (perm_count fun a => by simp only [U,List.count_cons]; ring)
  have e21 : read i j ν (.well false L (16 * ε) y :: .well false L (4 * ε) z :: U) R = _ :=
    e _ (.well false L (16 * ε) y :: .pole true y :: .well false L (4 * ε) z :: .pole true z ::
      [.pole false m]) (perm_count fun a => by simp only [U,List.count_cons]; ring)
  have ef : fork i j ν L ε R m y z = read i j ν (.well false L ε y :: .pole true y ::
      .well false L ε z :: .pole true z :: [.pole false m]) R := by
    rw [fork,← read_flip]
    exact e (.pole false m :: [.well false L ε y,.pole true y,.well false L ε z,.pole true z]) _
      (perm_count fun a => by simp only [List.count_cons]; ring)
  have ey : bare i j ν R y m = read i j ν [.pole false m,.pole true y] R :=
    e _ _ (List.Perm.swap _ _ _)
  have ez : bare i j ν R z m = read i j ν [.pole false m,.pole true z] R :=
    e _ _ (List.Perm.swap _ _ _)
  simp only [U] at e11 e22 e01 e02 e10 e20 e12 e21
  simp only [poleWord,List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.sum_univ_three,
    Fin.succ_zero_eq_one,Fin.succ_one_eq_two,Bool.not_true,Bool.not_false,ite_true,and_self,
    Bool.false_eq_true,ite_false,e11,e22,e01,e02,e10,e20,e12,e21,ef,ey,ez]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
