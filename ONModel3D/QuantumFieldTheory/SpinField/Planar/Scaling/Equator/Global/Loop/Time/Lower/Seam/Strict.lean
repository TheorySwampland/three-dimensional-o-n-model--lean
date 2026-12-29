module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
public import UniqueCFT.Conformal.Strict.Result
public import UniqueCFT.Entropy.Pulse.Increment
public import UniqueCFT.Conformal.Collar.Reserve
public import UniqueCFT.Entropy.Pulse.Exhaustion
public import UniqueCFT.Entropy.Pulse.Hull

/-! A remote test detects the loss of any local observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Seam

open Filter Set Metric
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {N : Net H} {Ω : H} {R r : ℝ}
    {A B X Y D P : Set ℂ}

variable [TopologicalSpace.SeparableSpace H]

theorem strict (hΩ : ‖Ω‖ = 1) {Q L E : VonNeumannAlgebra H}
    (hs : Q ≤ L) (ha : Apart L E) (hq : Cyclic Q Ω) (he : Cyclic E Ω)
    (ht : (spatialGain Ω).test E) (hi : FiniteInfo Ω E L)
    (hle : mutualInfo Ω E L ≤ mutualInfo Ω E Q) : L = Q := by
  apply spatial_strict hΩ hs ha hq he ht
  rw [hi.charge_inclusion hΩ (vacuum hΩ).recovery (spatial_approximable ht) hs ha]
  exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hle)

omit [TopologicalSpace.SeparableSpace H] in
theorem exhaust (N : Net H) (Ω : H) (ha : IsOpen A) :
    ∃ U : ℕ → Set ℂ, (∀ n, IsOpen (U n)) ∧ (∀ n, closure (U n) ⊆ A) ∧
      Inner Ω (fun n => planeNet N (U n)) (planeNet N A) := by
  obtain ⟨V,_,hc,hv,hN⟩ := exists_exhaustion N (UniqueCFT.Geometry.Pulse.isOpen_develop ha)
  choose B hb _ hs hi using fun n => interior_development ha (hc n) (hv n)
  refine ⟨B,hb,hs,limitHull.inner ?_ (fun n =>
    planeNet_monotone N (subset_closure.trans (hs n))) Ω⟩
  rw [planeNet_open N ha]
  apply hN.trans
  refine limitHull.mono fun n => ?_
  rw [planeNet_open N (hb n)]
  exact N.mono (subset_closure.trans (hi n))

theorem recover (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (ha : IsOpen A) (hp : IsOpen P) (hn : P.Nonempty) (hs : P ⊆ A)
    (hx : IsOpen X) (hb : Bornology.IsBounded X) (hne : X.Nonempty) (hd : Disjoint A X)
    (hi : FiniteInfo G.vacuum (planeNet G.net X) (planeNet G.net A))
    (hle : ∀ B Y : Set ℂ, IsOpen B → closure B ⊆ A → IsOpen Y → closure Y ⊆ X →
      mutualInfo G.vacuum (planeNet G.net Y) (planeNet G.net B) ≤
      mutualInfo G.vacuum (planeNet G.net X) (planeNet G.net P)) :
    planeNet G.net A = planeNet G.net P := by
  obtain ⟨D,hD,hD',hda⟩ := exhaust G.net G.vacuum ha
  obtain ⟨E,hE,hE',hex⟩ := exhaust G.net G.vacuum hx
  refine strict hΩ (hm.isotone hs) (hm.locality hd) (Notch.plane_cyclic G P hp hn)
    (Notch.plane_cyclic G X hx hne) (Curve.bounded_test G hm hx hb) hi ?_
  apply le_of_tendsto' (hi.tendsto_inner hΩ hda)
  intro i
  have hfi := hi.mono hΩ le_rfl (hda.subset i)
  apply le_of_tendsto' (hfi.tendsto_inner_left hΩ
    ((hm.locality hd).symm.mono le_rfl (hda.subset i)) hex)
  exact fun j => hle _ _ (hD i) (hD' i) (hE j) (hE' j)

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
