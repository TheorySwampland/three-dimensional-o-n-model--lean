module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Near
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Real lattice preparations at the origin and a distant point on
one coordinate ray. The lattice directions and both signs of the
two-point functional are fixed before taking any limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Detection.Positive (Window)
variable {a : κ → ℝ} {X Y : κ → ι → Wall.Observable}
  {P : ℝ × κ × ι → Wall.Pair} {q : Fin 3}

def position (q : Fin 3) (N : ι → ℕ) (y : ℝ) (_ : κ) (j : ι) : Site :=
  Pi.single q (⌊y * N j⌋₊ : ℤ)

def translated (q : Fin 3) (N : ι → ℕ) (a : κ → ℝ) (d : ℝ)
    (Y : κ → ι → Wall.Observable) (y : ℝ) (ε : κ) (j : ι) : Wall.Observable :=
  ⟨fun σ => (a ε) ^ (-d) * Y ε j (shift (position q N y ε j) σ),
    continuous_const.mul ((Y ε j).continuous.comp (continuous_shift _))⟩

theorem remote (q : Fin 3) (hC : 0 < C) (hn : Tendsto N l atTop)
    (ha : Tendsto a m (𝓝 0)) (hY : ∀ᶠ ε in m, 0 < a ε ∧ Window l N (Y ε) (a ε) d C) :
    Remote l m N (translated q N a d Y) (position q N) d C := by
  refine ⟨hC,?_,?_⟩
  · intro y hy
    refine .of_forall fun ε => ?_
    have hu : Tendsto (fun j => (N j : ℝ)) l atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    refine ((tendsto_nat_floor_mul_div_atTop hy.le).comp hu).congr fun j => ?_
    simp only [Function.comp_apply,position,Pi.norm_single,Int.norm_natCast]
  · intro y _ δ hδ
    filter_upwards [hY,ha.eventually_le_const hδ] with ε hε hu
    exact ⟨a ε,Y ε,hε.1,hu,hε.2,.of_forall fun _ _ => rfl⟩

/-- The initial pair is used only on indices outside the eventual
range where the two preparations are supported in disjoint regions. -/
private def empty : Wall.Pair :=
  ⟨∅,neighborhood ∅,Finset.Subset.refl _,0,0,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun _ => le_rfl,fun _ => le_rfl⟩

private theorem split_source {U W : Wall.Observable} {n : ℕ}
    (hU : ∀ σ, 0 ≤ U σ) (hW : ∀ σ, 0 ≤ W σ)
    (hu : DependsOn U (box n : Set Site))
    (hw : DependsOn W {x : Site | 3 * (n : ℝ) ≤ ‖x‖}) (hn : 0 < n) :
    ∃ P : Wall.Pair, P.X = U ∧ P.Y = W := by
  have hp : DependsOn W (box (n+1) : Set Site)ᶜ := by
    refine hw.mono ?_
    intro x hx h
    have hh := Critical.mem_box_norm.mp h
    push_cast at hh
    have hi : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    change 3 * (n : ℝ) ≤ ‖x‖ at hx
    linarith only [hi,hh,hx]
  exact ⟨⟨box n,box (n+1),Critical.Activation.neighborhood_box n,U,W,hu,hp,hU,hW⟩,rfl,rfl⟩

theorem preparations (q : Fin 3) (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hC : 0 < C)
    (hn : Tendsto N l atTop) (ha : Tendsto a m (𝓝 0))
    (h : ∀ᶠ ε in m, 0 < a ε ∧ Window l N (X ε) (a ε) d C ∧
      Window l N (Y ε) (a ε) d C ∧ ∀ᶠ j in l, (∀ σ, 0 ≤ X ε j σ) ∧ (∀ σ, 0 ≤ Y ε j σ)) :
    ∃ P : ℝ × κ × ι → Wall.Pair,
      Detection.Positive.Represents l m a d X P ∧
      Represents l m (translated q N a d Y) d P ∧
      Near (limits l m) (fun z => N z.2.2) P d ∧ Far (limits l m) (fun z => N z.2.2) P := by
  classical
  have hr := remote q hC hn ha (Y := Y) (d := d)
    (h.mono fun _ he => ⟨he.1,he.2.2.1⟩)
  obtain ⟨D,_,hfull⟩ := Detection.Positive.full (l := l) (N := N) ht hd hC
  let U (z : ℝ × κ × ι) : Wall.Observable := (a z.2.1) ^ (-d) • X z.2.1 z.2.2
  let W (z : ℝ × κ × ι) : Wall.Observable :=
    z.1 ^ (2 * d) • translated q N a d Y z.1 z.2.1 z.2.2
  let H (z : ℝ × κ × ι) := ∃ P : Wall.Pair, P.X = U z ∧ P.Y = W z
  have hh : ∀ᶠ z in limits l m, H z := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [eventually_ge_atTop 6] with y hy
    have hy' : 0 < y := by linarith
    refine eventually_curry_iff.mpr ?_
    filter_upwards [h,ha.eventually_le_const (by norm_num : (0 : ℝ) < 1/16),
      eventually_curry_iff.mp (hr.support ht hd hn y hy')] with ε hε he hx
    have hv := hfull hε.1 (show 16 * a ε ≤ 1 by linarith only [he]) hn hε.2.1
    filter_upwards [hv,hε.2.2.2,hx,hn.eventually (eventually_gt_atTop 0)] with j hj hpos hw hj'
    have hp := hε.1
    have hl : DependsOn (X ε j) (box (N j) : Set Site) := by simpa using hj.1
    refine split_source (n := N j) (U := U (y,ε,j)) (W := W (y,ε,j)) ?_ ?_ ?_ ?_ hj'
    · exact fun σ => mul_nonneg (Real.rpow_pos_of_pos hp _).le (hpos.1 σ)
    · exact fun σ => mul_nonneg (Real.rpow_pos_of_pos hy' _).le
        (mul_nonneg (Real.rpow_pos_of_pos hp _).le (hpos.2 _))
    · exact fun _ _ e => congrArg ((a ε) ^ (-d) * ·) (hl e)
    · intro σ τ e
      exact congrArg (y ^ (2 * d) * ·) (hw fun x hx => e x
        ((mul_le_mul_of_nonneg_right (show 3 ≤ y / 2 by linarith) (Nat.cast_nonneg _)).trans hx))
  let P (z : ℝ × κ × ι) : Wall.Pair := if hz : H z then hz.choose else empty
  have hX : Detection.Positive.Represents l m a d X P := by
    filter_upwards [hh] with z hz σ
    unfold P
    rw [dite_eq_left hz,hz.choose_spec.1]
    rfl
  have hY : Represents l m (translated q N a d Y) d P := by
    filter_upwards [hh] with z hz σ
    unfold P
    rw [dite_eq_left hz,hz.choose_spec.2]
    rfl
  exact ⟨P,hX,hY,Detection.Positive.near ht hd hC hn ha
    (h.mono fun _ he => ⟨he.1,he.2.1⟩) hX,hr.far ht hd hn hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
