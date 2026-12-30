module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Column.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend a uniform thermal rectangle estimate to the rank price of longer open words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle

open Filter StatisticalMechanics
open Planar.Recovery.Plane.Balance.Joint
open Planar.Recovery.Plane.Balance.Heat.Board
open scoped Classical Matrix.Norms.L2Operator

def HasRectangle : Prop :=
  ∃ K ≥ (0 : ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (m t b : ℕ+),
      Even m.val → Even t.val → 2*R.val ≤ m.val → m.val ≤ C*R.val →
      2*R.val ≤ t.val → t.val ≤ C*R.val → R ≤ b → b.val ≤ C*R.val →
      ∀ᶠ n in atTop,
        mass (Column.panel (Time.interval (Strip.Column.Layer.layer β n m b) t.val)) ≤
          Real.exp ((m.val : ℝ)*t.val*b.val*Strip.Flat.pressure β+K*b.val+ε*R.val)

theorem rank_of_rectangle (hrectangle : HasRectangle) (q : ℕ) (hq : 2 ≤ q) :
    ∃ K ≥ (0 : ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (m d b : ℕ+) (g : ℕ),
        Even m.val → Even d.val → Even (d.val-g-1) →
        2*R.val ≤ m.val → m.val ≤ C*R.val → 2*R.val ≤ d.val → d.val ≤ C*R.val →
        2*R.val ≤ d.val-g-1 → R ≤ b → b.val ≤ C*R.val →
        ∀ᶠ n in atTop,
          Column.Rank (Time.interval (Strip.Column.Layer.layer β n m b) (q*d.val-g))
            (Real.exp ((m.val : ℝ)*((q*d.val-g : ℕ) : ℝ)*b.val*Strip.Flat.pressure β+K*b.val+ε*R.val)) := by
  obtain ⟨Kr,hKr,hrect⟩ := hrectangle
  obtain ⟨Kl,hKl,hlast⟩ := Strip.Column.Layer.last_exp
  refine ⟨(q : ℝ)*Kr+Kl,by positivity,?_⟩
  intro C ε hC hε
  let δ := ε/((q : ℝ)+1)
  let C' := C+1
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hC' : 0 < C' := by dsimp only [C']; positivity
  filter_upwards [hrect hC hδ,Periodic.periodic hC' hδ] with R hR hflat
  intro β m d b g hme hde hte hm hm' hd hd' ht hb hb'
  have htpos : 0 < d.val-g-1 := by have := R.pos; omega
  let t : ℕ+ := ⟨d.val-g-1,htpos⟩
  have ht' : (t.val : ℝ) ≤ C*R.val :=
    (Nat.cast_le.mpr (Nat.sub_le (d.val-g) 1 |>.trans (Nat.sub_le d.val g))).trans hd'
  have hm₀ : R ≤ m := by change R.val ≤ m.val; omega
  have hRpos : 0 < (R.val : ℝ) := Nat.cast_pos.mpr R.pos
  have hCinc : C ≤ C' := by dsimp only [C']; linarith
  have hscale := mul_le_mul_of_nonneg_right hCinc hRpos.le
  have hr' : (R.val : ℝ) ≤ C'*R.val := by
    have hc : 1 ≤ C' := by dsimp only [C']; linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hRpos.le
  filter_upwards [hR β m d b hme hde hm hm' hd hd' hb hb',
    hR β m t b hme hte hm hm' ht ht' hb hb',
    hflat β R m b le_rfl hm₀ hb hr' (hm'.trans hscale) (hb'.trans hscale)] with n hnD hnT hnF
  let V (l : ℕ) := (m.val : ℝ)*l*b.val*Strip.Flat.pressure β
  let rectCost (l : ℕ) := Real.exp (V l+Kr*b.val+δ*R.val)
  let lastCost := Real.exp (V 1+Kl*b.val+δ*R.val)
  have hlog : Real.log ‖Strip.Flat.layer β n m b‖ ≤ V 1+δ := by
    apply (mul_le_mul_iff_of_pos_left hRpos).mp
    simp only [V,Nat.cast_one,mul_one]
    nlinarith only [(abs_le.mp hnF.1).2,hnF.2.1]
  have hnorm : ‖Strip.Flat.layer β n m b‖ ≤ Real.exp (V 1+δ*R.val) := by
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (Strip.Flat.layer_norm_pos β n m b)] at he
    have hr : (1 : ℝ) ≤ R.val := by exact_mod_cast (Nat.succ_le_of_lt R.pos)
    have hδR : δ ≤ δ*R.val := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr hδ.le
    exact he.trans (Real.exp_le_exp.mpr (add_le_add le_rfl hδR))
  have hterminal : Column.Separate (Strip.Column.Layer.layer β n m b) Column.contract lastCost := by
    refine (hlast β n m b).weaken (fun _ h => h) ?_
    calc
      _ ≤ Real.exp (Kl*b.val)*Real.exp (V 1+δ*R.val) :=
        mul_le_mul_of_nonneg_left hnorm (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring
  let j := q-2
  have hj : j+1+1 = q := by dsimp only [j]; omega
  have hlen : (j+1)*d.val+t.val+1 = q*d.val-g := by
    have ht₀ : t.val = d.val-g-1 := rfl
    have hmul : q*d.val = (j+1)*d.val+d.val := calc
      _ = (j+1+1)*d.val := congrArg (·*d.val) hj.symm
      _ = _ := by rw [Nat.add_mul,one_mul]
    rw [hmul]
    omega
  have hRank := Column.separated_rank j
    (show mass (Column.panel (Time.interval (Strip.Column.Layer.layer β n m b) d.val)) ≤ rectCost d.val from hnD)
    (show mass (Column.panel (Time.interval (Strip.Column.Layer.layer β n m b) t.val)) ≤ rectCost t.val from hnT)
    hterminal
  have hj' : ((j+1 : ℕ) : ℝ)+1 = (q : ℝ) := by exact_mod_cast hj
  have hV : ((j+1 : ℕ) : ℝ)*V d.val+V t.val+V 1 = V (q*d.val-g) := by
    rw [← hlen]
    simp only [V,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  have hK : ((j+1 : ℕ) : ℝ)*Kr+Kr+Kl = (q : ℝ)*Kr+Kl := by
    rw [← hj']
    ring
  have hδ' : ((j+1 : ℕ) : ℝ)*δ+δ+δ = ε := by
    have he : ((q : ℝ)+1)*δ = ε := by
      dsimp only [δ]
      exact mul_div_cancel₀ _ (by positivity)
    rw [← hj'] at he
    linarith only [he]
  have hprice :
      (rectCost d.val)^(j+1)*rectCost t.val*lastCost =
        Real.exp (V (q*d.val-g)+((q : ℝ)*Kr+Kl)*b.val+ε*R.val) := by
    dsimp only [rectCost,lastCost]
    rw [← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add]
    congr 1
    calc
      _ = (((j+1 : ℕ) : ℝ)*V d.val+V t.val+V 1) +
          (((j+1 : ℕ) : ℝ)*Kr+Kr+Kl)*b.val +
          (((j+1 : ℕ) : ℝ)*δ+δ+δ)*R.val := by ring
      _ = _ := by rw [hV,hK,hδ']
  rw [hlen,hprice] at hRank
  exact hRank

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle
end
