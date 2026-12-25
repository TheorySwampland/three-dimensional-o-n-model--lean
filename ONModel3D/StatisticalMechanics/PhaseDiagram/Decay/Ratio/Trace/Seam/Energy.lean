module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle

/-! The energy of one side of a seam with a Gaussian record, plateau/seamfield.md (1).
The factors `W` of the seam are a real field and a quadratic penalty in the coordinates
outside the plane of the labels, so the energy is stable and keeps the rotation of the
plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open Product
open StatisticalMechanics.LeeYang (Admits admits_field linearField bias)
open LayerBridge.Capacity (exchange continuous_exchange)
open FixedCenter.Large.Charge

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {b : I → ℝ} {ξ : I × Fin N → ℝ}

/-- The coordinates outside the plane of the labels. -/
def Outer (i j l : Fin N) : Prop := l ≠ i ∧ l ≠ j

instance (i j l : Fin N) : Decidable (Outer i j l) := inferInstanceAs (Decidable (_ ∧ _))

/-- The field of a record. -/
def field (i j : Fin N) (b : I → ℝ) (ξ : I × Fin N → ℝ) (x : I) (l : Fin N) : ℝ :=
  if Outer i j l then √(b x) * ξ (x, l) else 0

/-- The penalty of the seam. -/
def penalty (i j : Fin N) (b : I → ℝ) (x : I) (l : Fin N) : ℝ :=
  if Outer i j l then b x / 2 else 0

/-- The logarithm of the factors of the seam on one side. -/
def tail (i j : Fin N) (b : I → ℝ) (ξ : I × Fin N → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ x, ∑ l, (field i j b ξ x l * (σ x).val l - penalty i j b x l * (σ x).val l ^ 2)

/-- The energy of one side with the factors of the seam. -/
def energy (i j : Fin N) (u v : E → I) (J : E → ℝ) (b : I → ℝ) (ξ : I × Fin N → ℝ)
    (σ : I → Spin N) : ℝ := exchange u v J σ + tail i j b ξ σ

omit [Fintype I] in
theorem continuous_site (l : Fin N) (x : I) : Continuous fun σ : I → Spin N => (σ x).val l :=
  (EuclideanSpace.proj l).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

theorem continuous_tail (i j : Fin N) (b : I → ℝ) (ξ : I × Fin N → ℝ) :
    Continuous (tail (N := N) i j b ξ) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun l _ =>
    (continuous_const.mul (continuous_site l x)).sub
      (continuous_const.mul ((continuous_site l x).pow 2))

theorem continuous_energy (i j : Fin N) (u v : E → I) (J : E → ℝ) (b : I → ℝ)
    (ξ : I × Fin N → ℝ) : Continuous (energy i j u v J b ξ) :=
  (continuous_exchange (u := u) (v := v) (J := J) N).add (continuous_tail i j b ξ)

theorem admits_energy (i j : Fin N) (u v : E → I) (hJ : ∀ e, 0 ≤ J e) (hb : ∀ x, 0 ≤ b x)
    (ξ : I × Fin N → ℝ) : Admits i (energy i j u v J b ξ) := by
  have h := ((admits_field i (field i j b ξ)).edges Finset.univ u v fun e _ => hJ e).pins
    (A := penalty i j b) (fun x l => by
      unfold penalty
      split_ifs
      exacts [div_nonneg (hb x) zero_le_two, le_rfl]) (fun x => by simp [penalty, Outer])
  convert h using 1
  funext σ
  have h1 (x : I) : ∑ l ∈ Finset.univ.erase i, field i j b ξ x l * (σ x).val l =
      ∑ l, field i j b ξ x l * (σ x).val l :=
    Finset.sum_erase _ (by simp [field, Outer])
  simp only [energy, exchange, tail, linearField, h1, bias, Finset.sum_sub_distrib]
  ring

omit [Fintype I] in
/-- The common rotation keeps the outer coordinates. -/
theorem outer_rotate (hij : i ≠ j) (t : ℝ) (σ : I → Spin N) (x : I) {l : Fin N}
    (hl : Outer i j l) :
    (rotateAll (((plane hij).single i).turn.rotation t) σ x).val l = (σ x).val l := by
  have h0 : (plane hij).sign l = 0 := by simp [plane, hl.1, hl.2]
  have h := (plane hij).coordinate_single (c := i) (by simp [plane]) t (σ x).val l
  rw [(plane hij).coordinate_zero h0, (plane hij).coordinate_zero h0, Pairing.phase,
    ite_eq_right hl.1, ite_eq_right (by simpa [plane] using hl.2), one_mul] at h
  exact_mod_cast h

theorem turned_energy (hij : i ≠ j) (u v : E → I) (J : E → ℝ) (b : I → ℝ)
    (ξ : I × Fin N → ℝ) : IsTurned hij (energy i j u v J b ξ) := by
  refine ⟨continuous_energy i j u v J b ξ, fun t σ => ?_⟩
  have h1 : exchange u v J (rotateAll (((plane hij).single i).turn.rotation t) σ) =
      exchange u v J σ :=
    Finset.sum_congr rfl fun e _ => congrArg (J e * ·) (LinearIsometryEquiv.inner_map_map _ _ _)
  rw [energy, energy, h1, tail, tail]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => ?_)
  by_cases hl : Outer i j l
  · rw [outer_rotate hij t σ x hl]
  · simp only [field, penalty, ite_eq_right hl, zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
