module

public import ONModel3D.StatisticalMechanics.Cylinder.Model.Continuous
public import ONModel3D.StatisticalMechanics.Cylinder.Compression.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Result

/-! The model angular test at the Gaussian representative, before
and after insertion of a finite-rank smoothing operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open scoped ComplexConjugate InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

def G (R : Action N d) (r : ℕ) (y : Square L) (a : Rotor.Field N) : ℂ :=
  K R (Rotor.turn L a) 1 (Fock.partition r (Fock.translation y))

theorem continuous_G (hR : IsType R) (hr : 0 < r) (y : Square L) : Continuous (G R r y) :=
  (continuous_K hR 1 (Fock.continuous_translation N hr y)).comp (Rotor.continuous_turn N L)

theorem identity (hR : IsType R) (hr : 0 < r) (y : Square L) :
    K R 1 1 (Fock.partition r (Fock.translation y)) = Energy.translated R r y := by
  unfold K
  simpa only [one_mul, mul_one] using Fock.translated hR hr y

theorem integrable_pull {X Y : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {p : X → Y} {f : Y → ℂ}
    (hp : Continuous p) (hf : Continuous f) : Integrable (fun x => f (p x)) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.comp hp).aestronglyMeasurable C
    (ae_of_all _ fun x => hC _ (Set.mem_univ _))

theorem integrable_K (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ)
    (A : Module.End ℂ (Carrier d)) {f : H N → ℂ} (hf : Continuous f) :
    Integrable (fun a => K R (Rotor.turn L a) A f) (Rotor.law N r ρ) :=
  integrable_pull (p := Rotor.turn L) (f := fun g => K R g A f)
    (Rotor.continuous_turn N L) (continuous_K hR A hf)

theorem integrable_G (hR : IsType R) (hr : 0 < r) (ρ : ℝ) (y : Square L) :
    Integrable (G R r y) (Rotor.law N r ρ) :=
  integrable_K hR L r ρ 1 (Fock.continuous_translation N hr y)

theorem integrable_test (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ)
    (A : Module.End ℂ (Carrier d)) {f : H N → ℂ} (hf : Continuous f) :
    Integrable (Function.uncurry fun a h => conj (LinearMap.trace ℂ _
      (R (Rotor.turn L a * h.val) * A)) * f h) ((Rotor.law N r ρ).prod (haar (H N))) :=
  integrable_pull (p := fun z : Rotor.Field N × H N => (Rotor.turn L z.1, z.2))
    (f := fun z => conj (LinearMap.trace ℂ _ (R (z.1 * z.2.val) * A)) * f z.2)
    (((Rotor.continuous_turn N L).comp continuous_fst).prodMk continuous_snd)
    (continuous_test hR A hf)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model
end
