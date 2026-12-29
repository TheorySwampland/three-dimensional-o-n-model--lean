module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Period.Definition

/-! Place the same defect in every sufficiently large square period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect.Period

open Filter UniqueCFT.Entropy
open Light.Slab.Angular (sectionAt)
open Light.Slab.Word (Period)

def side (g : Layout) (j : ℕ) : ℕ := 2*2^j*g.s.val

def padding (g : Layout) (d : ℕ+) (j : ℕ) : ℕ+ :=
  ⟨max 1 (side g j-d.val), lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)⟩

private theorem side_tendsto (g : Layout) : Tendsto (side g) atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun j => ?_) tendsto_id
  exact (show j < 2^j from Nat.lt_two_pow_self).le.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_right _ g.s.pos))

theorem padded_tendsto (g : Layout) (d : ℕ+) :
    Tendsto (fun j => (d+padding g d j).val) atTop atTop := by
  refine tendsto_atTop_mono (f := side g) (fun j => ?_) (side_tendsto g)
  change side g j ≤ d.val+max 1 (side g j-d.val)
  have h := le_max_right 1 (side g j-d.val)
  omega

def run (g : Layout) : Period where
  b j := g.d+padding g g.d j
  d j := g.u+padding g g.u j
  a j := Duality.Atlas.point g (padding g g.d j) (padding g g.u j)
  hb := padded_tendsto g g.d
  hd := padded_tendsto g g.u

theorem eventually_size (g : Layout) : ∀ᶠ j : ℕ in atTop,
    g.d.val+(padding g g.d j).val = 2*2^j*g.s.val ∧
    g.u.val+(padding g g.u j).val = 2*2^j*g.s.val := by
  filter_upwards [(side_tendsto g).eventually (eventually_gt_atTop g.d.val),
    (side_tendsto g).eventually (eventually_gt_atTop g.u.val)] with j hd hu
  change g.d.val+max 1 (side g j-g.d.val) = side g j ∧
    g.u.val+max 1 (side g j-g.u.val) = side g j
  omega

theorem section_inj (g : Layout) (S : Finset Sweep.Site) :
    ∀ᶠ j : ℕ in atTop, ∀ a c : ℕ+, g.d.val+a.val = 2*2^j*g.s.val →
      g.u.val+c.val = 2*2^j*g.s.val →
        Set.InjOn (sectionAt (Duality.Atlas.point g a c)) (↑S) := by
  filter_upwards [(run g).section_inj S, eventually_size g] with j hj ⟨hd,hu⟩ a c ha hc
  have ha' : a = padding g g.d j := Subtype.ext (Nat.add_left_cancel (ha.trans hd.symm))
  have hc' : c = padding g g.u j := Subtype.ext (Nat.add_left_cancel (hc.trans hu.symm))
  subst a
  subst c
  exact hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect.Period
