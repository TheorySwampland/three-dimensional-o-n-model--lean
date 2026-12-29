module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Path

/-! One thermal sample of an odd charge channel. The active free
law may move with the dyadic mesh. All comparisons and all charged
words at one mesh use that same law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation Stress.Fusion
open Collision.Ring (spinUnit factor link Stack)
open Harmonic.Spatial (index point)
open Stress.Fusion.Charge (reading representative_limit)
open Length.Return (Path Active Control)
open Bond (price)
open scoped Topology

structure Sample (ν : Path) (z : UnitFn) (K : Kernel 2) (Δ c : ℝ)
    (u : ℕ → ℕ) : Prop where
  late : Tendsto u atTop atTop
  control : Control ν z (price Δ late)
  pos : 0 < c
  spin : ∀ {v : ℕ → ℕ}, Tendsto v atTop (map u atTop) →
    ∀ {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n}, Function.Injective x →
    ∀ {y : ℕ → Fin n → Site}, Tendsto (fun i => point (v i) ∘ y i) atTop (𝓝 x) →
      Tendsto (fun i => spinUnit z (v i)^n * spinMoment (N := 2) (ν (v i)) l (y i)) atTop
        (𝓝 (c^n * K n l x))

variable {ν : Path} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ} {u : ℕ → ℕ}
    {v : ℕ → ℕ} {m : ℕ}

theorem Sample.fixed (h : Sample ν z K Δ c u) (l : Fin m → Fin 2)
    {x : Config 2 m} (hx : Function.Injective x) :
    Tendsto (fun k => spinUnit z k ^ m * spinMoment (N := 2) (ν k) l (index k ∘ x))
      (map u atTop) (𝓝 (c ^ m * K m l x)) := by
  rw [tendsto_map'_iff]
  exact h.spin (v := u) le_rfl l hx (y := fun i => index (u i) ∘ x)
    (tendsto_pi_nhds.mpr fun _ => (representative_limit _).comp h.late)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
