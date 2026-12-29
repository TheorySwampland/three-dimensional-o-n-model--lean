module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Cotangent.Observation

/-! Calibrate a marking of the actual pattern response by a linear
correction applied to the difference of the two adjacent readings.
The correction can vary with the cutoff and need only be specified
on the tangent columns of the stationary word experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Cotangent

open Terminal MvPowerSeries Module
open Reference (Channel)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read residue)

variable {A ι E α : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c M : ℕ} {K : Channel c A} {b : Basis ι ℝ E} {D : Reference.Detector A E}
    {p : Pattern A → MvPowerSeries ι ℝ} {F : ι → MvPowerSeries ι ℝ}
    {T : Observation ι α}

abbrev Projection (A ι : Type) (F : ι → MvPowerSeries ι ℝ) (M : ℕ) :=
  (Pattern A → QuotientRing ι F M) →ₗ[QuotientRing ι F M] ι → QuotientRing ι F M

def marking (p : Pattern A → MvPowerSeries ι ℝ) (J : Projection A ι F M) :
    Table ι (QuotientRing ι F M) := J ∘ Letter.tangent p F M

omit [DecidableEq ι] in
theorem difference (h : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (J : Projection A ι F M) (i j : ι) :
    J (update K _ (Letter.tangent p F M i) - Letter.tangent p F M i) j =
      ∑ k, read F M (pderiv i (F k)) * marking p J k j := by
  rw [h.transport hz,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl

/-- The detector plus a measured difference. -/
def corrected (K : Channel c A) (b : Basis ι ℝ E) (D : Reference.Detector A E)
    (L : Projection A ι F M) : Projection A ι F M :=
  column b D _ + L.comp (update K _ - LinearMap.id)

theorem calibrates (h : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (t : ι → ℝ) (hx : ∀ i, column b D _ p i = C (t i) + X i)
    (L : Projection A ι F M) :
    let H := marking p (corrected K b D L)
    Coordinates H ∧ ∀ i j, residue F M hz (H i j) = if i = j then 1 else 0 := by
  refine of_modulo hz hd fun j => ⟨fun k => marking p L k j,fun i => ?_⟩
  change column b D _ (Letter.tangent p F M i) j +
    L (update K _ (Letter.tangent p F M i) - Letter.tangent p F M i) j = _
  rw [difference h hz,Detector.unit_column b D p F M t hx]
  congr 1
  · by_cases he : i = j
    · subst i
      simp
    rw [Pi.single_eq_of_ne (Ne.symm he),ite_eq_right he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq ι] in
theorem transport (h : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (J : Projection A ι F M) {U : Table ι (QuotientRing ι F M)}
    (hu : ∀ i j, J (update K _ (Letter.tangent p F M i)) j =
      J (Letter.tangent p F M i) j + ∑ k, J (Letter.tangent p F M i) k * U k j) :
    Transport (marking p J) U := by
  intro i j
  rw [← difference h hz,map_sub,Pi.sub_apply,hu,add_sub_cancel_left]
  rfl

/-- Use a single comparison at each cutoff for the period and all
directional insertions. -/
theorem record (h : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (t : ι → ℝ) (hx : ∀ i, column b D _ p i = C (t i) + X i)
    (J L : Projection A ι F M) (y : α → QuotientRing ι F M)
    (hr : ∀ i, y (T.row i) = 0) (hs : ∀ z, (residue F M hz (y z) : ℂ) = T.seed z)
    (hc : ∀ i, J (Letter.tangent p F M i) = corrected K b D L (Letter.tangent p F M i))
    (hu : ∀ i j, J (update K _ (Letter.tangent p F M i)) j =
      J (Letter.tangent p F M i) j + ∑ k, J (Letter.tangent p F M i) k * y (T.shift (T.row j) k))
    (hi : Insertion T (marking p J) y) : Nonempty (Record T F hz M) := by
  have he : marking p J = marking p (corrected K b D L) := funext hc
  obtain ⟨h₁,h₂⟩ := calibrates h hz hd t hx L
  rw [← he] at h₁ h₂
  exact ⟨y,marking p J,hr,hs,h₂,h₁,transport h hz J hu,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Cotangent
end
