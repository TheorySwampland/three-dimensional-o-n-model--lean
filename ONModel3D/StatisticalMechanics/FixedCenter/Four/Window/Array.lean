module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Unseen

/-! Reorder the free Gaussian centers and trajectories by the original
edge label. Each edge receives a complete local sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

abbrev centers (E : Type) [Fintype E] (β : ℝ) :=
  Measure.pi fun _ : Center E => Normal.gauss β 0

abbrev paths (E : Type) [Fintype E] (m : ℕ) (Δ : ℝ) :=
  Measure.pi fun _ : Branch E => Polar.law m Δ 0

abbrev samples (E : Type) [Fintype E] (β : ℝ) (m : ℕ) (Δ : ℝ) :=
  Measure.pi fun _ : E => law β m Δ

def group (x : E → Sample m) : (Center E → ℂ) × (Branch E → Fin m → ℂ) :=
  (fun l => (x l.1).1 l.2, fun i => (x i.1.1).2 (i.1.2,i.2))

def pack (p : (V → Spin N) × (E → Sample m)) : Path N V E m :=
  ((p.1,(group p.2).1),(group p.2).2)

theorem read_pack (e : E) (p : (V → Spin N) × (E → Sample m)) :
    read e (pack p) = p.2 e := rfl

theorem continuous_pack : Continuous (pack (V := V) (N := N) (E := E) (m := m)) := by
  unfold pack group
  fun_prop

variable (G : Graph N V E) [Fintype E]

theorem path_array (E : Type) [Fintype E] (m : ℕ) (Δ : ℝ) :
    MeasurePreserving (fun z : E → Arm → Fin m → ℂ =>
      fun i : Branch E => z i.1.1 (i.1.2,i.2))
      (Measure.pi fun _ : E => Measure.pi fun _ : Arm => Polar.law m Δ 0) (paths E m Δ) := by
  have hp := measurePreserving_arrowCongr' (fun _ : E × Arm => Polar.law m Δ 0)
    (fun _ : Branch E => Polar.law m Δ 0) (Equiv.prodAssoc E Bool Bool).symm
    (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  exact hp.comp ((Convert.curry_preserving E Arm (Polar.law m Δ 0)).symm _)

theorem group_preserving (E : Type) [Fintype E] (β : ℝ) (m : ℕ) (Δ : ℝ) :
    MeasurePreserving group (samples E β m Δ) ((centers E β).prod (paths E m Δ)) := by
  have h := measurePreserving_arrowProdEquivProdArrow (Bool → ℂ) (Arm → Fin m → ℂ) E
    (fun _ => Measure.pi fun _ : Bool => Normal.gauss β 0)
    (fun _ => Measure.pi fun _ : Arm => Polar.law m Δ 0)
  exact (((Convert.curry_preserving E Bool (Normal.gauss β 0)).symm _).prod
    (path_array E m Δ)).comp h

variable [Fintype V]

abbrev reference (G : Graph N V E) (m : ℕ) (Δ : ℝ) :=
  (prior V N).prod (samples E G.β m Δ)

abbrev blank (G : Graph N V E) (m : ℕ) (Δ : ℝ) :=
  (Fill.fresh G).prod (paths E m Δ)

theorem pack_preserving (m : ℕ) (Δ : ℝ) :
    MeasurePreserving pack (reference G m Δ) (blank G m Δ) :=
  ((measurePreserving_prodAssoc (prior V N) (centers E G.β) (paths E m Δ)).symm _).comp
    ((MeasurePreserving.id (prior V N)).prod (group_preserving E G.β m Δ))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
