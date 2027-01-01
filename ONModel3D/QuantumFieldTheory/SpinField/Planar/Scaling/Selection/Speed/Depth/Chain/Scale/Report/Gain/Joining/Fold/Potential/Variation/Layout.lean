module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place the two exchange annuli on a common panel with an exponential error and an exponential price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Filter Finset Reference
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Real (exp exp_pos)
open scoped Classical Topology

variable {m k N n s d : ℕ} {e c C D ρ R : ℝ} {P : Precision}

structure Placed (P : Precision) (m k d N s : ℕ) (e D c C ρ : ℝ) : Prop where
  exact : P.reserve = jetReserve (charge d) d
  budget : JetBudget P (d+1)
  room : Within P (combine N m)
  start : s = N/jetLength (2*d+5)
  large : 16 ≤ s
  size : D ≤ P.H
  tail : exp (-(e*s)) ≤ P.E
  barrier : C*exp (-(c*s)) ≤ P.E^(2^(d+1)*k)
  error : P.err (charge d) ≤ exp (-(ρ*N))
  price : pathCost ρ N (P.H^(charge d)) ≤ exp (((charge d:ℝ)+6)*ρ*N)

theorem place (m k d : ℕ) (he : 0 < e) (hc : 0 < c) (D C : ℝ) :
    ∃ ρ > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∃ P s, Placed P m k d N s e D c C ρ := by
  let J := jetReserve (charge d) d
  let q := 2^(d+1)*k
  let R := max 1 (max ((J:ℝ)/e) (((J:ℝ)*q+1)/c))
  have hR : 1 ≤ R := le_max_left _ _
  have h₁ : (J:ℝ) ≤ e*R := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp ((le_max_left ..).trans (le_max_right ..))
  have h₂ : (J:ℝ)*q + 1 ≤ c*R := by
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨ρ,hρ,hsize⟩ := size hR _ (jetLength_pos (2*d+5))
  have ht : Tendsto (fun N : ℕ => ρ*N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hsize,ht.eventually_ge_atTop 256,
    ht.eventually (jetBudget_eventually (charge d) d),
    ht.eventually (eventual_constant D),ht.eventually (eventual_constant C),
    ht.eventually (eventual_constant (2*(1-exp (-ρ))⁻¹)),Ring.large_panel m hρ]
    with N hs hx hb hD hC hi hN
  let P := jetPrecision (charge d) d hx
  have hw : Within P (combine N m) := by
    have hh := (hN d hx).lower (Ring.combine_mono m (show N ≤ 2*N by omega))
    exact ⟨hh.length,hh.volume⟩
  refine ⟨P,N/jetLength (2*d+5),rfl,hb hx,hw,rfl,hs.1,hD,
    jetPrecision_tail hx hs.2 he h₁,jetPrecision_separate hx hs.2 hc hC h₂,
    price_error d hx,?_⟩
  refine (price_path hρ (hw.lower (le_combine N m)) le_rfl hi (charge d)).trans_eq ?_
  change exp (ρ*N)^(charge d+6) = _
  rw [← Real.exp_natCast_mul]
  push_cast
  exact congrArg _ (by ring)

theorem Placed.frame (h : Placed P m k d N s e D c C ρ) (hk : 0 < k) :
    ∃ l a w, Layout P k (d+1) s l a w N ∧ Room m s a w N := by
  obtain ⟨n,l,hl,hs,hN,_⟩ := forward_layout hk h.budget
    (h.room.lower (le_combine N m)) h.start h.large
  refine ⟨n,8*(2*l),3*(2*l),hl,?_⟩
  have hw := large_room m h.large hs hN
  rw [show 8*(2*l) = 16*l by omega]
  exact ⟨hw.cover,by omega,hw.inner,hw.cutoff,hw.size⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
