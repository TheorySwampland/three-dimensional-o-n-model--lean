module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone

/-! # Packets on one and two separated pairs

Continuity of the weight on the compact single site gives a common
bound on both replica orders, even at points arbitrarily close to
the omitted diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone

open MeasureTheory

variable (Z : Zone) {α : ℝ} {w : ↥Z.site → ℝ}

theorem weight_bound (hw : Continuous w) : ∃ M : ℝ, ∀ p, |w p| ≤ M := by
  let _ := isCompact_iff_compactSpace.mp Z.site_compact
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  exact ⟨M, fun p => (Real.norm_eq_abs _).symm.le.trans (hm p (Set.mem_univ _))⟩

def one (α : ℝ) (hw : Continuous w) : Packet α Z.single where
  left := Z.pair α
  right := Z.pair α
  weight := w
  continuous := hw
  bounded := Z.weight_bound hw
  integrable := by
    simp only [pair_fee, one_mul]
    exact integrable_const _

def twin (hl : 0 < α) (hu : α < 3/2) (hw : Continuous w) (b : Bool) :
    Packet α Z.double where
  left := Z.quad α b
  right := Z.quad α (!b)
  weight u := w ⟨u.val.1, u.property.1.1⟩ * w ⟨u.val.2, u.property.1.2⟩
  continuous := by
    apply Continuous.mul
    · apply hw.comp
      exact Continuous.subtype_mk (continuous_subtypeVal.fst) _
    · apply hw.comp
      exact Continuous.subtype_mk (continuous_subtypeVal.snd) _
  bounded := by
    obtain ⟨M, hm⟩ := Z.weight_bound hw
    refine ⟨M*M, fun u => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hm _) (hm _) (abs_nonneg _)
      ((abs_nonneg _).trans (hm ⟨u.val.1, u.property.1.1⟩))
  integrable := Z.integrable_quad hl hu b (!b)

/-- The normalized polynomial in the two replica placements. -/
def multiplier (hl : 0 < α) (hu : α < 3/2) (hw : Continuous w) (t : ℝ) (ξ : Probe) :
    DoubleAngle :=
  1 + (2*t) • (Z.one α hw).read ξ +
    t^2 • ((1/2:ℝ) • ((Z.twin hl hu hw true).read ξ + (Z.twin hl hu hw false).read ξ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone
end
