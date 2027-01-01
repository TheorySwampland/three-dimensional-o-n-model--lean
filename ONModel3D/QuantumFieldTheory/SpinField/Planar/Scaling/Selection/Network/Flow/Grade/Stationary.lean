module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Diagram

/-! All tuned readings use a single bounded analytic slice on the real stationary locus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Filter Mark
open Letter.Stationary (Generates)
open Letter.Period.Magnetic.Print (scaled canonical canonical_printed)
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Topology Classical

variable {κ σ : Type} [Fintype κ] [Fintype σ] {r : ℕ} {F : Frame κ} {o : F.Tables}
    {Z : Fin r → MvPowerSeries (Fin r) ℝ} {η : Wide}
    {g : σ → (Fin r → ℝ) → ℝ}


variable (T : Gain F o) {L : Mark.Space (MvPowerSeries (Fin r) ℝ) →ₗ[MvPowerSeries (Fin r) ℝ] (MvPowerSeries (Fin r) ℝ)} {U : (Fin r → ℝ) → Mark.Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → (MvPowerSeries (Fin r) ℝ))} {Y : Family → (MvPowerSeries (Fin r) ℝ)}
    {b : Book κ} (h : Physical Z L U) (hu : IsUnit (matrixAt F U 0))

def entryAt (T : Gain F o) (η : Wide) (b : Book κ) (U : (Fin r → ℝ) → Mark.Space ℝ →ₗ[ℝ] ℝ)
    (i : F.Tone) (z : (Fin r → ℝ)) :=
  T.a ^ total i.val.val * scaled F (Letter.Period.Magnetic.Print.canonical b F (U z) (dualAt F U z)) η.val i

include h hu

theorem Physical.entryAt (hd : ∀ y, gram F L (D y) = y) (hp : b.Printed L D F Y)
    (η : Wide) (i : F.Tone) :
    Realizes Z (scaled F (T.raised Y) η.val i) (Grade.entryAt T η b U i) := by
  have he : Y i.val.val = Letter.Period.Magnetic.Print.canonical b F L D i.val.val := hp _ i.val.property.1 i.property
  rw [T.scaled_raised,Algebra.smul_def,scaled,he]
  exact (Realizes.constant _ _).mul ((Realizes.constant _ _).mul (h.canonical b hu hd _))

theorem Physical.stationary (hd : ∀ y, gram F L (D y) = y) (hp : b.Printed L D F Y)
    (hi : Generates (fun i => complexSeries (Fin r) (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (ht : T.Extends Z Y η) :
    ∃ x : (Fin r → ℝ) → Table.Map F.Tone, AnalyticAt ℝ x 0 ∧ x 0 = F.slice T.sheet η.width ∧
      ∀ᶠ z in 𝓝 0, (fun i => g i z) = 0 → ∀ i, T.down (x z) i =
        scaled F (Letter.Period.Magnetic.Print.canonical b F (U z) (dualAt F U z)) η.val i := by
  obtain ⟨x,hx,h₀,hm⟩ := ht
  have hy (i : F.Tone) : Realizes Z (scaled F (T.raised Y) η.val i) (fun z => x z i) :=
    ⟨((Table.eval i).analyticAt _).comp hx, hm i⟩
  have he := identity hi hg hz (x := fun i z => x z i) hy (h.entryAt T hu hd hp η)
  have ha : ∀ᶠ z in 𝓝 0, ∀ i, AnalyticAt ℝ (fun y => x y i) z ∧
      AnalyticAt ℝ (Grade.entryAt T η b U i) z := by
    filter_upwards [hx.eventually_analyticAt,h.common b hu] with z hx' hc i
    exact ⟨((Table.eval i).analyticAt _).comp hx',
      analyticAt_const.mul (analyticAt_const.mul (hc i.val.val))⟩
  refine ⟨x,hx,h₀,?_⟩
  filter_upwards [he ha] with z h' h₁ i
  refine (T.down_apply (x z) i).trans ?_
  rw [show x z i = Grade.entryAt T η b U i z from h' h₁ i,Grade.entryAt,inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ (zero_lt_one.trans_le T.one).ne')]

theorem Physical.printed (hd : ∀ y, gram F L (D y) = y) (hp : b.Printed L D F Y)
    (hi : Generates (fun i => complexSeries (Fin r) (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (ht : T.Extends Z Y η) (hf : Fit F) :
    ∃ x : (Fin r → ℝ) → Table.Map F.Tone, AnalyticAt ℝ x 0 ∧ x 0 = F.slice T.sheet η.width ∧
      ∀ᶠ z in 𝓝 0, (fun i => g i z) = 0 → Similar (U z) →
      (∀ w : Family, w.1 = 0 → Mark.moment (U z) w = 1) →
      (∀ y, gram F (U z) (dualAt F U z y) = y) ∧
      b.Printed (U z) (dualAt F U z) F (T.actual η (x z)) := by
  obtain ⟨x,hx,h₀,hm⟩ := h.stationary T hu hd hp hi hg hz ht
  refine ⟨x,hx,h₀,?_⟩
  filter_upwards [hm,(h.dual hu).1] with z hr hD he hs h₁
  refine ⟨hD,?_⟩
  exact Letter.Period.Magnetic.Print.from_trace (o := o) (η := η)
    (t := Trace.base) (x := fun _ => T.down (x z)) hf hs
    (canonical_printed b F _ (dualAt F U z)) h₁ analyticAt_const (hr he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
