module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Null
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondLaw

/-! A nonconstant choice of signs for the angle differences around a
square forces an exceptional value of the spin at a change of sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {σ τ : SpinConfiguration 2} {x y z w : Site}

def ratio (σ : SpinConfiguration 2) (x y : Site) : Circle := point (σ x) / point (σ y)

def signed (b : Bool) (u : Circle) : Circle := if b then u else u⁻¹

theorem continuous_signed (b : Bool) : Continuous (signed b) := by
  cases b
  · exact continuous_inv
  · exact continuous_id

theorem continuous_ratio (x y : Site) : Continuous fun σ => ratio σ x y :=
  (point.continuous.comp (continuous_apply x)).div' (point.continuous.comp (continuous_apply y))

/-- The other three vertices determine only finitely many forbidden
squares of the spin at the first vertex. -/
def SquareRegular (σ : SpinConfiguration 2) : Prop :=
  ∀ x y z w : Site, y ≠ x → z ≠ x → w ≠ x → ∀ b c : Bool,
    ratio σ x y * ratio σ x z ≠ signed b (ratio σ z w) / signed c (ratio σ y w)

theorem ae_squareRegular (hg : IsGibbsState β μ) : ∀ᵐ σ ∂μ.toMeasure, SquareRegular σ := by
  unfold SquareRegular
  simp only [ae_all_iff]
  intro x y z w hy hz hw b c
  let F := fun σ => signed b (ratio σ z w) / signed c (ratio σ y w) *
    (point (σ y) * point (σ z))
  have hf : Continuous F :=
    (((continuous_signed b).comp (continuous_ratio z w)).div'
      ((continuous_signed c).comp (continuous_ratio y w))).mul
      ((point.continuous.comp (continuous_apply y)).mul (point.continuous.comp (continuous_apply z)))
  have he (σ) (η : Pattern 2 {x}) : F (fillRegion {x} σ η) = F σ := by
    simp [F,ratio,fillRegion,hy,hz,hw]
  filter_upwards [ae_square_ne hg x F hf he] with σ hσ
  intro heq
  rw [ratio,ratio,div_mul_div_comm,div_eq_iff_eq_mul] at heq
  exact hσ ((sq _).trans heq)

def Matches (σ τ : SpinConfiguration 2) (x y : Site) : Prop :=
  re (ratio τ x y) = re (ratio σ x y)

def Same (σ τ : SpinConfiguration 2) (x y : Site) : Prop := ratio τ x y = ratio σ x y

theorem ratio_rev (σ : SpinConfiguration 2) (x y : Site) : ratio σ y x = (ratio σ x y)⁻¹ :=
  (inv_div _ _).symm

theorem Matches.rev (h : Matches σ τ x y) : Matches σ τ y x := by
  rw [Matches,ratio_rev τ x y,ratio_rev σ x y]
  simpa only [re,Circle.coe_inv_eq_conj,Complex.conj_re] using
    (show (ratio τ x y : ℂ).re = (ratio σ x y : ℂ).re from h)

theorem same_rev : Same σ τ x y ↔ Same σ τ y x := by
  rw [Same,Same,ratio_rev τ x y,ratio_rev σ x y,inv_inj]

theorem Matches.choice (h : Matches σ τ x y) :
    ∃ b, ratio τ x y = signed b (ratio σ x y) := by
  rcases (re_eq_iff _ _).mp h with hs | hs
  · exact ⟨true,hs⟩
  · exact ⟨false,hs⟩

theorem Matches.inv_of_not_same (h : Matches σ τ x y) (hs : ¬ Same σ τ x y) :
    ratio τ x y = (ratio σ x y)⁻¹ :=
  ((re_eq_iff _ _).mp h).resolve_left hs

theorem ratio_square (τ : SpinConfiguration 2) (x y z w : Site) :
    ratio τ x y / ratio τ x z = ratio τ z w / ratio τ y w := by
  rw [ratio,ratio,ratio,ratio,div_div_div_cancel_left,div_div_div_cancel_right]

theorem SquareRegular.same (h : SquareRegular σ) (hy : y ≠ x) (hz : z ≠ x) (hw : w ≠ x)
    (hxz : Matches σ τ x z) (hyw : Matches σ τ y w) (hzw : Matches σ τ z w)
    (hs : Same σ τ x y) : Same σ τ x z := by
  by_contra hn
  obtain ⟨b,hb⟩ := hzw.choice
  obtain ⟨c,hc⟩ := hyw.choice
  apply h x y z w hy hz hw b c
  have he := ratio_square τ x y z w
  rw [show ratio τ x y = ratio σ x y from hs,hxz.inv_of_not_same hn,div_inv_eq_mul,hb,hc] at he
  exact he

theorem SquareRegular.same_iff (h : SquareRegular σ) (hy : y ≠ x) (hz : z ≠ x) (hw : w ≠ x)
    (hxy : Matches σ τ x y) (hxz : Matches σ τ x z) (hyw : Matches σ τ y w)
    (hzw : Matches σ τ z w) : Same σ τ x y ↔ Same σ τ x z :=
  ⟨h.same hy hz hw hxz hyw hzw,h.same hz hy hw hxy hzw hyw⟩

theorem matches_of_bondField (h : bondField 2 τ = bondField 2 σ) (x : Site) (i : Fin 3) :
    Matches σ τ x (x + Pi.single i 1) := by
  have he : bondValue 2 (x,i) τ = bondValue 2 (x,i) σ :=
    congrArg Subtype.val (congrFun h (x,i))
  rw [bondValue_apply,bondValue_apply,inner_eq,inner_eq] at he
  exact he

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
