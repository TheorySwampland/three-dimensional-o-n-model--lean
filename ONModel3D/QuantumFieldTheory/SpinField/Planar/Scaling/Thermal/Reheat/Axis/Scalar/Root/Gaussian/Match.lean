module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Sight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Choose

/-! To select a report on a single row it suffices to compare
the mixed readings with one earlier mesh at each required accuracy.
No limit law enters the row test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open scoped Topology

variable {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {F : Entries} {m : ℕ}

def Matches (b : Length.Band) (a z : Spacing) (X : ℕ → Table) (r : ℕ → ℕ)
    (j : ℕ) : Prop :=
  ∀ m ≤ j, r m ≤ j → Close b a z (X j) (X (r m)) m

def Anchored (b : ℕ → Length.Band) (a z : ℕ → Spacing) (X : ℕ → ℕ → Table)
    (F : Entries) (r : ℕ → ℕ) : Prop :=
  ∀ m, ∀ j ≥ r m, Fits b a z (fun k => X k j) F m

variable {r : ℕ → ℕ} {X : ℕ → ℕ → Table}

theorem Anchored.matches_at (h : Anchored b a z X F r) (j : ℕ) :
    ∀ᶠ k in atTop, Matches (b k) (a k) (z k) (X k) r j := by
  refine (eventually_all_finite (Set.finite_Iic j)).mpr fun m _ => ?_
  by_cases hm : r m ≤ j
  · exact ((h m j hm).close (h m (r m) le_rfl)).mono fun _ hk _ => hk
  exact Eventually.of_forall fun _ hh => (hm hh).elim

theorem Anchored.reads (h : Anchored b a z X F r) {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop)
    (hm : ∀ᶠ k in atTop, Matches (b k) (a k) (z k) (X k) r (u k)) :
    Reads b a z (fun k => X k (u k)) F := by
  refine reads_of_close fun m => ⟨_,h m (r m) le_rfl,?_⟩
  filter_upwards [hm,hu.eventually_ge_atTop m,hu.eventually_ge_atTop (r m)] with k hk hk₁ hk₂
  exact hk m hk₁ hk₂

theorem Anchored.joint (h : Anchored b a z X F r) (ha : Vanishing a)
    {a' z' : ℕ → Spacing} {Y : ℕ → ℕ → Table} {G : Entries} {s : ℕ → ℕ}
    (h' : Anchored b a' z' Y G s) :
    ∃ u : ℕ → ℕ, Reads b a z (fun k => X k (u k)) F ∧
      Reads b a' z' (fun k => Y k (u k)) G := by
  let P k j := Matches (b k) (a k) (z k) (X k) r j ∧
    Matches (b k) (a' k) (z' k) (Y k) s j
  have hp : ∀ᶠ j in atTop, ∀ᶠ k in atTop, P k j :=
    Eventually.of_forall fun j => (h.matches_at j).and (h'.matches_at j)
  obtain ⟨hm,hu⟩ := choose_good ha hp
  exact ⟨_,h.reads hu (hm.mono fun _ hk => hk.1),
    h'.reads hu (hm.mono fun _ hk => hk.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
end
