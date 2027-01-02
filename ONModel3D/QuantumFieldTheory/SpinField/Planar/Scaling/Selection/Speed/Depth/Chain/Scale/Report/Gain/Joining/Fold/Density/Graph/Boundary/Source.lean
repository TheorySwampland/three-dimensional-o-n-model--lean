module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Conversion

/-! Evaluate the actual source with zero lower rows and the measured normalizations. The signed powers act only on its input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Network.Flow (Wide Frame Tuning Weight Symbol)
open scoped Topology _root_.Ring Classical

variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V} {α u : Wide} {δ θ : ℝ}

local notation "G₀" => Fin r → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ
local notation "W₀" => (κ ⊕ Fin 2) → ℝ
local notation "A₀" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ
open Time (Margin Flat)
open Chart.Phase (geometric)


open Density.Graph.Exterior (sampled)
variable (s : F.Solvable ι N r o V)

def raw : F.Quantity o ((κ × κ) ⊕ (κ × Fin 2)) :=
  (F.propagator s.ladder rfl s.climb rfl).elim
    (F.fixed N (F.geometric s.climb rfl) rfl) rfl rfl

def inverseSymbol : F.Quantity o ((κ ⊕ Fin 2) × (κ ⊕ Fin 2)) :=
  Symbol.bordered (F.propagator s.ladder rfl s.climb rfl)
    (F.fixed N (F.geometric s.climb rfl) rfl) rfl rfl s.steady N.normal s.point

set_option maxHeartbeats 2500000 in
theorem inverse_near (α : Wide) :
    ∀ᶠ T in 𝓝 o, sampled (inverseSymbol s) α T = (point s α T)⁻¹ʳ := by
  filter_upwards [(inverseSymbol s).sampled_eq rfl,(raw s).sampled_eq rfl]
    with T hi hs
  change sampled (inverseSymbol s) α T =
    (Flow.border N.normal ((raw s).sampled α T))⁻¹ʳ
  refine Flow.matrix_ext fun i j => ?_
  unfold sampled
  erw [Flow.entry_matrix,hi α,Flow.bounded_finite,hs α,inverseSymbol,Symbol.bordered,Symbol.through_form]
  rfl

variable (h : Margin F δ)

def entrance : Flat (Time.discount F δ)
    (F.source N s.density rfl (F.geometric s.climb rfl) rfl) :=
  h.source N (h.located s).cell rfl (F.geometric s.climb rfl) rfl

theorem old_close :
    (h.located s).close = (entrance s h).respond (K := inverseSymbol s) rfl rfl := rfl

def rhs (α u : Wide) (θ : ℝ) (c : Fin 2) (T : F.Tables) : A₀ :=
  inject.comp (value (color (entrance s h) c) α θ (phase s α u T) T)

variable {s}

set_option maxHeartbeats 2800000 in
theorem point_value (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (ht : Time.discount F δ < θ) :
    ∀ᶠ T in 𝓝 o, ∀ c, (point s α T).comp (initial h s α u θ c T) = rhs s h α u θ c T := by
  have hm := (phase_analytic s hα).continuousAt.tendsto
  rw [phase_zero data hα] at hm
  filter_upwards [hm.eventually (recover_near _ hθ),inverse_near s α,
    unit_near (point_analytic s α) (point_unit s α)] with T he hi hT c
  let A := (inverseSymbol s).pull (fun q : (κ ⊕ Fin 2) × κ => (q.1,.inl q.2)) .of_discrete
  have hb : A.weight = Weight.one := Symbol.pull_one rfl _ _
  have hc := color_act_value (entrance s h) A hb rfl c α T h.unit.1 ht he.1 he.2
  have hz : initial h s α u θ c T =
      (sampled A α T).comp (value (color (entrance s h) c) α θ (phase s α u T) T) := hc
  rw [hz,show sampled A α T = (sampled (inverseSymbol s) α T).comp inject from
    actual_block _ _ _,hi]
  ext1 x
  exact congrArg (fun C : (W₀) →L[ℝ] W₀ => C (rhs s h α u θ c T x))
    (_root_.Ring.mul_inverse_cancel _ hT)

theorem point_solution (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (ht : Time.discount F δ < θ) :
    ∀ᶠ T in 𝓝 o, ∀ c,
      let B := phase s α u T
      twist (point s α T) (delay s α (Time.discount F δ) T B) B
        (value (color (near h data hα hθ) c) α θ B T) = rhs s h α u θ c T := by
  filter_upwards [point_value h data hα hθ ht,solved_near h data hα θ,near_value h data hα hθ ht]
    with T hi hs hz c
  dsimp only
  rw [hz,hs,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
