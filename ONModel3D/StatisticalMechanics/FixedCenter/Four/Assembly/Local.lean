module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly.Pair
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Result

/-! The upper bound on the field is chosen before the prism dimensions, the amplified field, and the observation mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly

open MeasureTheory Filter PhaseDiagram Four.Stream
open Regime (C b R)
open Five.Closure (scale slack p)
open Five.Exchange (Cost)
open Leaf (Side)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {u v : E → ℝ} {t W β : ℝ} {n l : ℕ}

theorem side_card (V E : Type) [Fintype V] [Fintype E]
    (hc : Fintype.card E = 3 * Fintype.card V) :
    (Fintype.card (Side E) : ℝ) = 6 * (Fintype.card V : ℝ) := by
  rw [show Fintype.card (Side E) = Fintype.card E * 2 from
    (Fintype.card_prod _ _).trans (by rw [Fintype.card_bool]),hc]
  push_cast
  ring

theorem local_bound (hβ : 0 < β) (A : Cost N (6*β)) : Final.Local A := by
  intro W hW
  have hp := zero_le_one.trans (Spot.one_le_constant N β)
  obtain ⟨K,hK,hw⟩ := Payment.bound hβ (Ready.D_nonneg hβ) hW.le hp A
  obtain ⟨T,hT,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((Regime.eventually_small hβ).and hw)
  refine ⟨T,hT,K,hK,?_⟩
  intro t ht hT' l hl V E _ _ _ _ _ G v he hd hc net hv hr hrdy
  subst β
  obtain ⟨r,ha⟩ := h (show t ∈ Set.Ioo 0 T from ⟨ht,hT'⟩)
  obtain ⟨s,hs,hp'⟩ := pair r hd hc hv hl hrdy hr A net
  refine Final.pair_mono hp' ?_
  have he' : (Fintype.card E:ℝ) = 3 * (Fintype.card V:ℝ) := by exact_mod_cast hc
  exact ha r _ _ _ _ _ _ s l (Nat.cast_nonneg _) (side_card V E hc) he'
    (Tilted.gain_nonneg G _) (Final.gain_double G (fun e => 2^l*v e)) le_rfl hs hl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly
end
