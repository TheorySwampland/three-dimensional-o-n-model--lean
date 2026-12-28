module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Lattice.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Lattice.Secant

/-! A measurement at a fixed positive angular resolution. The radius
ratio can move in the mesh limit. Only the pole and increments
with strictly separated additions require a limiting reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop.Lattice (charge angle_pos width)


variable {S : Finset Sweep.Site → ℝ} {I : Set ℝ} {r : ℕ → ℝ}
    {d R v κ M x u y : ℝ} {n l : ℕ}

def pole (S : Finset Sweep.Site → ℝ) (R r : ℝ) :=
  diskCost S R + diskCost S (R + 2*r) -
    2 * (entropy S (R+r) r (12*angleWidth) - entropy S (R+r) r (4*angleWidth))

theorem pole_eq (hb : SiteBound S M) (h : Gap (R+v) v) :
    pole S R v = (actual S h).contact := by
  have hf := Lattice.value_eq hb h (by decide : 0 < 1)
  rw [Lattice.sum_endpoint S h (by decide : 0 < 1), Lattice.value, Nat.cast_one] at hf
  unfold pole
  linarith only [hf]

structure Slot (x u y : ℝ) : Prop where
  left : 0 ≤ x
  base : 0 < u
  right : 0 ≤ y
  short : u ≤ π/2
  total : x+u+y ≤ π + π/2

theorem Slot.separate (a : Slot x u y) (h : Gap d v) :
    0 < v/16 * sin u ∧
      ∀ z ∈ (Lattice.ends d v x u y).left, ∀ w ∈ (Lattice.ends d v x u y).right,
        v/16 * sin u ≤ dist z w := by
  have hs := sin_pos_of_pos_of_lt_pi a.base (by linarith only [a.short,pi_pos])
  exact ⟨mul_pos (div_pos h.pos (by norm_num)) hs,
    fun _ hz _ hw => Lattice.Direction.distance h a.left a.base.le a.total hz hw⟩


theorem endpoint_slot (hn : 0 < n) (hl : l ∈ Finset.Ioc (4*n) (12*n)) :
    Slot (Loop.arc n) (Loop.arc n) (((l:ℝ)-2)*Loop.arc n) := by
  obtain ⟨hl,hl'⟩ := Finset.mem_Ioc.mp hl
  have hu := angle_pos hn
  have hlo : (2:ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
  have hhi : (l:ℝ) ≤ 12*n := by exact_mod_cast hl'
  have hm := mul_le_mul_of_nonneg_right hhi hu.le
  have hc := le_mul_of_one_le_left hu.le (Nat.one_le_cast.mpr hn)
  rw [mul_assoc, width hn, angleWidth] at hm
  rw [width hn,angleWidth] at hc
  exact ⟨hu.le,hu,mul_nonneg (sub_nonneg.mpr hlo) hu.le,
    by linarith only [hc,pi_pos],by linarith only [hm]⟩

/-- The time sequence and region entropy are the same at every
fixed opening. There is no convergence hypothesis at zero base. -/
structure Measurement (S : Finset Sweep.Site → ℝ) (r : ℕ → ℝ) (I : Set ℝ) where
  J : ℝ → ℝ
  D : ℝ → ℝ → ℝ → ℝ → ℝ
  large : Tendsto r atTop atTop
  sector : I ⊆ Ioo (1/2) 2
  poles : ∀ κ ∈ I, Tendsto (fun p : ℕ × ℝ => pole S (p.2*r p.1) (r p.1))
    (atTop ×ˢ 𝓝[I] κ) (𝓝 (J κ))
  piece : ∀ κ ∈ I, ∀ x u y, Slot x u y →
    Tendsto (fun p : ℕ × ℝ => charge S (p.2*r p.1 + r p.1) (r p.1) x u y)
      (atTop ×ˢ 𝓝[I] κ) (𝓝 (D κ x u y))

namespace Measurement

variable (a : Measurement S r I)

def reading (n : ℕ) (κ : ℝ) := a.J κ -
  2 * ∑ l ∈ Finset.Ioc (4*n) (12*n),
    a.D κ (Loop.arc n) (Loop.arc n) (((l:ℝ)-2)*Loop.arc n)

include a in
theorem gap (hκ : κ ∈ I) (hv : 0 < v) : Gap (κ*v+v) v :=
  ⟨hv,by linarith only [mul_lt_mul_of_pos_right (a.sector hκ).1 hv]⟩

theorem limit (hb : SiteBound S M) (hκ : κ ∈ I) (hn : 0 < n) :
    Tendsto (fun p : ℕ × ℝ => Lattice.value S (p.2*r p.1) (r p.1) n)
      (atTop ×ˢ 𝓝[I] κ) (𝓝 (a.reading n κ)) := by
  have ht := tendsto_finsetSum (Finset.Ioc (4*n) (12*n)) fun l hl =>
    a.piece κ hκ _ _ _ (endpoint_slot hn hl)
  refine ((a.poles κ hκ).sub (ht.const_mul 2)).congr' ?_
  filter_upwards [tendsto_fst.eventually (a.large.eventually (eventually_gt_atTop 0)),
    tendsto_snd.eventually self_mem_nhdsWithin] with z hz hw
  rw [Lattice.value_eq hb (a.gap hw hz) hn, pole_eq hb (a.gap hw hz)]
  rfl

theorem specialize {f : ℕ × ℝ → ℝ} {b : ℝ} (hκ : κ ∈ I)
    (hf : Tendsto f (atTop ×ˢ 𝓝[I] κ) (𝓝 b)) :
    Tendsto (fun i => f (i,κ)) atTop (𝓝 b) :=
  hf.comp (show Tendsto (fun j : ℕ => (j,κ)) atTop (atTop ×ˢ 𝓝[I] κ) from
    tendsto_id.prodMk (tendsto_const_nhdsWithin hκ))

theorem fixed_limit (hb : SiteBound S M) (hκ : κ ∈ I) (hn : 0 < n) :
    Tendsto (fun j => Lattice.value S (κ*r j) (r j) n) atTop (𝓝 (a.reading n κ)) := by
  exact specialize hκ (a.limit hb hκ hn)

theorem continuous (hb : SiteBound S M) (hn : 0 < n) : ContinuousOn (a.reading n) I := by
  intro κ hκ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_,hu,_,hv,hh⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (a.limit hb hκ hn) _ (half_pos hε))
  filter_upwards [hv,self_mem_nhdsWithin] with v hv' hi
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply le_of_tendsto ((a.fixed_limit hb hi hn).dist (tendsto_const_nhds (x := a.reading n κ)))
  filter_upwards [hu] with i hi'
  exact (hh hi' hv').le

theorem anti (hs : StripEntropy S M) (hκ : κ ∈ I) (hn : 0 < n) (hl : n ≤ l) :
    a.reading l κ ≤ a.reading n κ := by
  apply le_of_tendsto_of_tendsto (a.fixed_limit hs.site hκ (hn.trans_le hl))
    (a.fixed_limit hs.site hκ hn)
  filter_upwards [a.large.eventually (eventually_gt_atTop 0)] with j hj
  exact Lattice.value_anti hs (a.gap hκ hj) hn hl

end Measurement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio
end
