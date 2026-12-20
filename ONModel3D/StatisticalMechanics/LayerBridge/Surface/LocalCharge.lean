module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.LocalAverage
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Uniform
import all ONModel3D.StatisticalMechanics.LayerBridge.Surface.Compare

/-! A fixed thickness controls the charge uniformly even for two
independently chosen finite exterior conditions, os/vector/surface.md,
lines 3–10 and 42–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory LayerChain PhaseDiagram

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {ρ : State N β}

theorem charge_buffered (hp : IsPureGibbsState β ρ.val) (ht : IsTranslationInvariant ρ.val)
    (hu : ∀ ν, IsGibbsState β ν →
      (∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) ν = ν) → ν = ρ.val)
    (hβ : 0 ≤ β) (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℕ, ∀ᶠ L in atTop, ∀ μ ν : ProbabilityMeasure (SpinConfiguration N),
      Buffered k L w β μ → Buffered k L w β ν →
      charge k (face k L) hβ r 0 μ ν ≤
        charge k (face k L) hβ r 0 ρ.val ρ.val + ε * (face k L).card := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨b,hb⟩ := eventually_tiling (N := N) k hβ r he'
  obtain ⟨w,hw⟩ := average_buffered hp hu (continuous_charge N k (face k b) hβ r 0)
    (mul_pos he' (area_pos k b))
  refine ⟨w,?_⟩
  filter_upwards [hb, (tendsto_inner b).eventually hw, eventually_ge_atTop (2*b)]
    with L hL hU hl μ ν hμ hν
  have hi : radius b (index b L) ≤ L := by have := (index_bounds b L hl).1; omega
  have hs : ((face k (radius b (index b L))).card : ℝ) ≤ (face k L).card :=
    Nat.cast_le.mpr (Finset.card_le_card (face_mono k hi))
  have hr := hL 0 ρ.val ρ.val
  simp only [(translationInvariant_iff _).mp ht, Finset.sum_const, nsmul_eq_mul] at hr
  exact compare_scaled (area_pos k b) (area_pos k _) hs he (hL 0 μ ν) hr
    (hU μ ν (hμ.mono hi le_rfl) (hν.mono hi le_rfl))

def SmallCharge (N : ℕ+) (hβ : 0 ≤ β) (k : Fin 3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r w : ℕ, ∀ᶠ L in atTop,
    ∀ μ ν : ProbabilityMeasure (SpinConfiguration N), Buffered k L w β μ →
      Buffered k L w β ν → charge k (face k L) hβ r 0 μ ν ≤ ε * (face k L).card

theorem smallCharge_of_stationary (hp : IsPureGibbsState β ρ.val)
    (ht : IsTranslationInvariant ρ.val) (hu : ∀ ν, IsGibbsState β ν →
      (∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) ν = ν) → ν = ρ.val) (hβ : 0 ≤ β)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, ∀ᶠ L in atTop,
      charge k (face k L) hβ r 0 ρ.val ρ.val ≤ ε * (face k L).card) :
    SmallCharge N hβ k := by
  intro ε he
  obtain ⟨r,hr⟩ := hs _ (half_pos he)
  obtain ⟨w,hw⟩ := charge_buffered hp ht hu hβ r (half_pos he)
  refine ⟨r,w,?_⟩
  filter_upwards [hr, hw] with L hl hu μ ν hμ hν
  exact (hu μ ν hμ hν).trans ((add_le_add hl le_rfl).trans_eq (by rw [← add_mul, add_halves]))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
