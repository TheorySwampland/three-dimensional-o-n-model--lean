module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Raised
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Profile
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Mixture

/-! Regularity of the two inserted profile densities and the radial comparison factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

theorem continuous_amplitude (G : Graph N V E) (i : V) (k : ℕ) :
    Continuous (fun p => amplitude G p i k) :=
  (((G.continuous_A i true).comp continuous_fst.fst).norm.mul
    ((G.continuous_A i false).comp continuous_fst.fst).norm).pow k

theorem amplitude_clear (G : Graph N V E) (p : Profile N V E) (i : V) (k : ℕ) :
    amplitude G (View.clear G p) i k = amplitude G p i k := by
  simp only [amplitude, View.clear, View.norm_pose]

variable [Fintype V] [Fintype E] [Fintype J]

theorem continuous_weight (G : Graph N V E) (s : ℝ)
    (ξ : J → XY.Charge (Table V E)) (b : J → ℝ) (q : XY.Charge (Table V E)) :
    Continuous (weight G s ξ b q) := by
  have hh : Continuous (fun p => Sum.elim (rates G s p) b) := by
    refine continuous_pi fun i => ?_
    cases i with
    | inl e => exact (continuous_apply e).comp (View.continuous_rates G s)
    | inr j => exact continuous_const
  exact (View.continuous_rho G s).mul
    ((Decay.Growth.Chain.continuous_coupling (Sum.elim (graph G) ξ) q).comp hh)

theorem map_le [DecidableEq V] [DecidableEq E] (G : Graph N V E)
    (hs : 0 < s) (hL : 4 ≤ L) (X : Finset V) (Y : Finset E) :
    (radial N V E).map (Elevate.change G s L X Y) ≤
      ENNReal.ofReal (volumePrice N X Y) • radial N V E := by
  have hn := (Raise.constant_pos N).le
  rw [volumePrice, ENNReal.ofReal_mul (pow_nonneg hn _), ENNReal.ofReal_pow hn,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact Elevate.map_change G hs hL X Y

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
