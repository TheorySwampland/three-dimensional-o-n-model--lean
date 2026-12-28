module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result

/-! Low-degree balanced tables and the three-leg comparison on the
positive-field lattice, with all physical positions arbitrary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open PhaseDiagram PhaseDiagram.Decay
open PhaseDiagram.Threshold (Side project)
open Growth (table triple table_flip)
open scoped Topology

variable {I : Type} {h : ℝ}

theorem stationary (hh : 0 < h) : IsTranslationInvariant (state h) :=
  (ExternalField.selectedState_spec (by decide) betaChi_pos (ExternalField.unit 0) hh).stationary

theorem ordinary_limit (hh : 0 < h) (x y : Site) :
    Tendsto (fun L : Side => Split.pair (rotor L hh.le) (project L x) (project L y))
      atTop (𝓝 (twoPoint (state h) (y-x))) :=
  (two_limit hh (y-x)).congr (fun L => by rw [map_sub,Split.periodic_pair])

theorem single (hh : 0 < h) (x y : Site) :
    table 0 1 (state h) {x} {y} = twoPoint (state h) (y-x) := by
  have ht := Trail.word_limit hh {x} {y}
  simp only [Trail.word,Multiset.map_singleton,Multiset.prod_singleton] at ht
  exact tendsto_nhds_unique ht (ordinary_limit hh x y)

theorem placed_single (hh : 0 < h) (p : I → Site) (x y : I) :
    balanced h p {x} {y} = twoPoint (state h) (p y - p x) := by
  simp [balanced,single hh]

theorem placed_three (h : ℝ) (p : I → Site) (x y z : I) :
    balanced h p {x,x} {y,z} = triple 0 1 (state h) (p x) (p y) (p z) := by
  simp [balanced,triple]

theorem double (hh : 0 < h) (x y : Site) :
    table 0 1 (state h) {x,x} {y,y} = Charge.kernel (state h) (x-y) := by
  have he := Growth.table_translate (i := 0) (j := 1) (stationary hh) {x-y,x-y} {0,0} y
  simp only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,sub_add_cancel,
    zero_add] at he
  refine he.trans ?_
  change table 0 1 (state h) {x-y,x-y} {0,0} = _
  rw [Split.table_four]
  simp only [Bridge.fourPoint,Charge.kernel,sq,div_mul_div_comm]

theorem triangle_limit (hh : 0 < h) (x y z : Site) :
    Tendsto (fun L : Side => Split.triple (rotor L hh.le) (project L x) (project L y)
      (project L z)) atTop (𝓝 (triple 0 1 (state h) x y z)) := by
  rw [triple,table_flip]
  simpa only [Split.triple,Trail.word,Multiset.insert_eq_cons,Multiset.map_cons,
    Multiset.prod_cons,Multiset.map_singleton,Multiset.prod_singleton,sq] using
      Trail.word_limit hh {y,z} {x,x}

theorem triangle_nonneg (hh : 0 < h) (x y z : Site) :
    0 ≤ triple 0 1 (state h) x y z := Trail.word_nonneg hh _ _

theorem triangle (hh : 0 < h) (x y z w : Site) :
    triple 0 1 (state h) x y z * twoPoint (state h) (w-x) ≤
      triple 0 1 (state h) x y w * twoPoint (state h) (z-x) +
      triple 0 1 (state h) x z w * twoPoint (state h) (y-x) := by
  refine le_of_tendsto_of_tendsto' ((triangle_limit hh x y z).mul (ordinary_limit hh x w))
    (((triangle_limit hh x y w).mul (ordinary_limit hh x z)).add
      ((triangle_limit hh x z w).mul (ordinary_limit hh x y))) fun L => ?_
  let R := rotor L hh.le
  have he (v : Site) : Bridge.response R.graph 1 (some (project L v)) (some (project L x)) =
      Split.pair R (project L x) (project L v) := by
    rw [Bridge.response_comm,Ghost.ordinary]
    rfl
  have ht := Bridge.pairResponse_triangle R.graph (q := 1) zero_le_one
    (some (project L y)) (some (project L z)) (some (project L w)) (some (project L x))
  simp only [Split.triple_eq,he] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
