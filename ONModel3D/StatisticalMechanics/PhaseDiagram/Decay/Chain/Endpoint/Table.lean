module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Cauchy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Positive.Point

/-! The three readings of the open chain in the units of the radius, and their limits at
separate points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Growth (table triple)
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a b x y z : Space} {r ε : ℝ} {L : ℕ}

theorem mean_pair (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (a b x y : Site) :
    mean i j ν R [.site false a,.site true b,.pole true x,.pole false y] =
      table i j ν {b,x,x} {a,y,y} / (double i j ν R ^ 2 * axial i j ν R) := by
  have hv (σ : SpinConfiguration N) :
      value i j ν R [.site false a,.site true b,.pole true x,.pole false y] σ =
      (((double i j ν R ^ 2 * (Real.sqrt (axial i j ν R) * Real.sqrt (axial i j ν R)))⁻¹ : ℝ) : ℂ) *
        Growth.labels i j {b,x,x} {a,y,y} σ := by
    simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Atom.site,Atom.value,
      signed,ite_true,Bool.false_eq_true,ite_false,Growth.labels,Multiset.insert_eq_cons,
      Multiset.map_cons,Multiset.map_singleton,Multiset.prod_cons,Multiset.prod_singleton,
      Finsupp.sum_single_index,Complex.ofReal_zero,zero_mul,Complex.ofReal_one,one_mul,mul_one,
      map_pow]
    push_cast
    simp only [mul_inv,div_eq_mul_inv]
    ring
  simp only [mean,hv]
  rw [integral_const_mul,Complex.re_ofReal_mul,table]
  rw [Real.mul_self_sqrt (Growth.axial_pos h hij R).le,div_eq_inv_mul]

theorem mean_order (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (a b m y z : Site) :
    mean i j ν R [.site false a,.site false b,.pole false m,.pole true y,.pole true z] =
      table i j ν {y,y,z,z} {a,b,m,m} / (double i j ν R ^ 3 * axial i j ν R) := by
  have hv (σ : SpinConfiguration N) :
      value i j ν R [.site false a,.site false b,.pole false m,.pole true y,.pole true z] σ =
      (((double i j ν R ^ 3 * (Real.sqrt (axial i j ν R) * Real.sqrt (axial i j ν R)))⁻¹ : ℝ) : ℂ) *
        Growth.labels i j {y,y,z,z} {a,b,m,m} σ := by
    simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Atom.site,Atom.value,
      signed,ite_true,Bool.false_eq_true,ite_false,Growth.labels,Multiset.insert_eq_cons,
      Multiset.map_cons,Multiset.map_singleton,Multiset.prod_cons,Multiset.prod_singleton,
      Finsupp.sum_single_index,Complex.ofReal_zero,zero_mul,Complex.ofReal_one,one_mul,mul_one,
      map_pow]
    push_cast
    simp only [mul_inv,div_eq_mul_inv]
    ring
  simp only [mean,hv]
  rw [integral_const_mul,Complex.re_ofReal_mul,table]
  rw [Real.mul_self_sqrt (Growth.axial_pos h hij R).le,div_eq_inv_mul]

theorem mean_bare (R : ℕ) (x y : Site) : mean i j ν R [.pole true x,.pole false y] =
    table i j ν {x,x} {y,y} / double i j ν R ^ 2 := by
  have hv (σ : SpinConfiguration N) : value i j ν R [.pole true x,.pole false y] σ =
      (((double i j ν R ^ 2)⁻¹ : ℝ) : ℂ) * Growth.labels i j {x,x} {y,y} σ := by
    simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Atom.value,
      signed,ite_true,Bool.false_eq_true,ite_false,Growth.labels,Multiset.insert_eq_cons,
      Multiset.map_cons,Multiset.map_singleton,Multiset.prod_cons,Multiset.prod_singleton,
      mul_one,map_pow]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  simp only [mean,hv]
  rw [integral_const_mul,Complex.re_ofReal_mul,table,div_eq_inv_mul]

/-- The first moment of the mark at `x`. -/
def mass (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (a b x : Space) : ℝ :=
  triple i j ν (corner R x) (corner R a) (corner R b) / 2 / (double i j ν R * axial i j ν R)

/-- The antisymmetric difference of the marks at `x` and `y`. -/
def swing (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (a b x y : Space) : ℝ :=
  turn i j ν (corner R a) (corner R b) (corner R x) (corner R y) /
    (double i j ν R ^ 2 * axial i j ν R)

/-- The bound of the third moment of the marks at `x`, `y` and `z`. -/
def cost (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (a b x y z : Space) :
    ℝ := third i j ν (corner R a) (corner R b) (corner R x) (corner R y) (corner R z) /
      (double i j ν R ^ 3 * axial i j ν R)

/-- The limit of one order of the third moment, with the mark `m` in the middle. -/
def order (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (ε : ℝ) (R : ℕ)
    (a b m y z : Space) : ℝ :=
  2 * coefficient i j ν R * (‖a - y‖⁻¹ * ‖b - y‖⁻¹ * bare i j ν R z m +
    ‖a - z‖⁻¹ * ‖b - z‖⁻¹ * bare i j ν R y m) + (‖a - y‖⁻¹ * ‖b - z‖⁻¹ +
      ‖a - z‖⁻¹ * ‖b - y‖⁻¹) * fork i j ν L ε R m y z

theorem mass_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (he : Expansion i j ν)
    (hk : Constant i j ν) (hε : 0 < ε) (hr : 32 * ε ≤ r)
    (La : ‖a‖ + r < L) (Lb : ‖b‖ + r < L) (Lx : ‖x‖ + r < L) (hab : Far r a b) (hax : Far r a x)
    (hbx : Far r b x) : Tendsto (fun R => mass i j ν R a b x -
      coefficient i j ν R * (‖a - x‖⁻¹ * ‖b - x‖⁻¹)) atTop (𝓝 0) := by
  have h1 := (leg_one he hk hε hr La Lb Lx hab hax hbx).div_const 2
  rw [zero_div] at h1
  refine h1.congr fun R => ?_
  have h2 : read i j ν [.spot true a,.spot true b,.pole false x] R = _ := mean_triple h hij R _ _ _
  rw [h2,mass]
  ring

theorem swing_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (he : Expansion i j ν)
    (hk : Constant i j ν) (hx : Exclude i j ν)
    (hn : Null i j ν) (hε : 0 < ε) (hr : 64 * ε ≤ r) (La : ‖a‖ + r < L) (Lb : ‖b‖ + r < L)
    (Lx : ‖x‖ + r < L) (Ly : ‖y‖ + r < L) (hab : Far r a b) (hax : Far r a x) (hay : Far r a y)
    (hbx : Far r b x) (hby : Far r b y) (hxy : Far r x y) :
    Tendsto (fun R => swing i j ν R a b x y - (‖a - y‖⁻¹ * ‖b - x‖⁻¹ - ‖a - x‖⁻¹ * ‖b - y‖⁻¹) *
      link i j ν L ε R x y) atTop (𝓝 0) := by
  have h1 := leg_pair he hk hx hn hε hr Lb La Lx Ly hab.symm hbx hby hax hay hxy
  have h2 := leg_pair he hk hx hn hε hr La Lb Lx Ly hab hax hay hbx hby hxy
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr fun R => ?_
  have e (a b : Space) : read i j ν [.spot false a,.spot true b,.pole true x,.pole false y] R = _ :=
    mean_pair h hij R _ _ _ _
  rw [e,e,swing,turn,norm_sub_rev b a]
  ring

theorem cost_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (he : Expansion i j ν)
    (hk : Constant i j ν) (hx : Exclude i j ν)
    (hn : Null i j ν) (hε : 0 < ε) (hr : 64 * ε ≤ r) (La : ‖a‖ + r < L) (Lb : ‖b‖ + r < L)
    (Lx : ‖x‖ + r < L) (Ly : ‖y‖ + r < L) (Lz : ‖z‖ + r < L) (hab : Far r a b)
    (hax : Far r a x) (hay : Far r a y) (haz : Far r a z) (hbx : Far r b x) (hby : Far r b y)
    (hbz : Far r b z) (hxy : Far r x y) (hxz : Far r x z) (hyz : Far r y z) :
    Tendsto (fun R => cost i j ν R a b x y z - (order i j ν L ε R a b x y z +
      order i j ν L ε R a b y x z + order i j ν L ε R a b z x y) / 8) atTop (𝓝 0) := by
  have h1 := leg_triple he hk hx hn hε hr La Lb Lx Ly Lz hab hax hay haz hbx hby hbz hxy hxz hyz
  have h2 := leg_triple he hk hx hn hε hr La Lb Ly Lx Lz hab hay hax haz hby hbx hbz hxy.symm hyz hxz
  have h3 := leg_triple he hk hx hn hε hr La Lb Lz Lx Ly hab haz hax hay hbz hbx hby hxz.symm
    hyz.symm hxy
  have h4 := ((h1.add h2).add h3).div_const 8
  simp only [add_zero,zero_div] at h4
  refine h4.congr fun R => ?_
  have e (m y z : Space) : read i j ν [.spot false a,.spot false b,.pole false m,.pole true y,
      .pole true z] R = _ := mean_order h hij R _ _ _ _ _
  rw [e,e,e,cost,third]
  simp only [order]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
