module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Table

/-! The arbitrary translated sign table gives exactly the periodic
activation polynomial in the comparison of os/vector/activate.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {T : Type} [AddCommGroup T] {k : ℕ} {q : Site →+ T}

def translated (q : Site →+ T) (p : Fin k → Slot i j) (b : Site → Fin k → Bool) :
    Table Site T i j k :=
  fun x t => ⟨q (x + (p t).1),(p t).2,b x t⟩

theorem translated_inj (p : Fin k → Slot i j) (b : Site → Fin k → Bool)
    {A : Finset Site} (hi : Set.InjOn q (A : Set Site)) (t : Fin k) :
    Set.InjOn (fun x => (translated q p b).site x t) (A : Set Site) := by
  intro x hx y hy he
  change q (x + (p t).1) = q (y + (p t).1) at he
  rw [map_add,map_add] at he
  exact hi hx hy (add_right_cancel he)

variable [Fintype T] (β : ℝ) (q : Site →+ T) (e : Residual i j) (h : ℝ)
  (p : Fin k → Slot i j) (b : Site → Fin k → Bool)

theorem translated_value (x : Site) (η : PeriodicConfig N T) :
    multiplier (fullWeight (translated q p b x)) η =
      shifted x (window p (b x)) (extendPeriod q η) := by
  rw [multiplier_full]
  change _ = window p (b x) (shift x (extendPeriod q η))
  rw [window_apply]
  rfl

theorem translated_reading (x : Site) :
    (translated q p b).reading β q (homogeneous T e h) x ∅ =
      readings (fieldState β q e.val h) (window p (b x)) := by
  rw [Table.reading,Table.active_empty,show multiplier (fullWeight (translated q p b x)) =
    (fun η => shifted x (window p (b x)) (extendPeriod q η)) from funext (translated_value q p b x),
    avg_extend β q e h (shifted x (window p (b x))).continuous]
  have ht := (translationInvariant_iff _).mp (stationary_fieldState β q e.val h) x
  exact (integral_translate x _ (window p (b x)).continuous).symm.trans
    (congrArg (fun ρ => readings ρ (window p (b x))) ht)

theorem translated_mass (A : Finset Site) (s : ℝ) :
    mass A ((translated q p b).ratio β q (homogeneous T e h)) s =
      ∫ σ, batch A p b s σ ∂(fieldState β q e.val h).toMeasure := by
  rw [Table.mass_eq _ _ _ (admissible_homogeneous T e h),
    ← avg_extend β q e h (continuous_batch A p b s)]
  simp only [translated_value,batch]

def removalRate (k : ℕ) : ℝ := large k / small k

theorem removalRate_nonneg (k : ℕ) : 0 ≤ removalRate k :=
  (div_pos (large_pos _) (small_pos _)).le

theorem translated_pressure (A : Finset Site) (hi : Set.InjOn q (A : Set Site))
    (hp : PositivePairs β q i j) (hc : CovarianceBound β q i j)
    (hw : WardBound A (translated q p b).site
      ((translated q p b).pair β q (homogeneous T e h)) h (removalRate k))
    (hh : 0 < h) {δ : ℝ} (hd : 0 < δ)
    (hδ : δ ≤ activityRadius (large k) (removalRate k) k) :
    (∫ σ, batch A p b (δ*h) σ ∂(fieldState β q e.val h).toMeasure) ≤
      Real.exp (δ*h * (∑ a ∈ A, readings (fieldState β q e.val h) (window p (b a))) +
        pressureRate (large k) (insertionRate k) k * δ^2 * h * A.card) := by
  have he := (translated q p b).pressure β q hp hc (admissible_homogeneous T e h)
    (translated_inj p b hi) hw (removalRate_nonneg k) hh hd hδ
  simpa only [translated_mass,translated_reading] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
