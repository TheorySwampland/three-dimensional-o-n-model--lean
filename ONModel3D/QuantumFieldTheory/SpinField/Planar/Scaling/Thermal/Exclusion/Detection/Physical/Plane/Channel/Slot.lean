module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Transpose.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Placement

/-! Both sides of the moved experiment have positive sources
with all fixed-radius prediction bounds. Reflect the transposed
kernel before forming its lower-plane forecast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics
open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Label)
open Selection.Threshold (Fiber)
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure Window)
open Wall.Separation.Patch (Reading Valid normalizedLaw)
open Wall.Separation.Patch.Density (behind reverse reverse_price window_price paid)
open Stiffness.Markov (mirror reindex)
open Axial (far conjugate)
open scoped Topology InnerProductSpace

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N} {H : Signed.Sector P Γ}
    {Y : H.Family C R} {k : Label Γ} {m : ℕ} {δ : ℝ} {L : Filter (ℕ × ι)}
    {A : Frame P l} {d e : ℝ} {K J : Family N Axial.width}

open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open Boundary (centered)

def Slots (l : Filter ι) (N c : ι → ℕ) (δ : ℝ) (R : ι → Pair) : Prop :=
  ∃ (X Y : ι → Reading) (B : ℝ), Heat.Source l N X ∧ Heat.Source l N Y ∧
    ∀ᶠ i in l, ∀ σ, centered (c i) (R i).source σ =
      B * behind ⌊δ*N i⌋₊ (X i) (reindex (mirror 2 0) σ) * behind ⌊δ*N i⌋₊ (Y i) σ

theorem price_of_preparation {χ : P.Charge} {M : ℝ}
    (hn : Tendsto N l atTop) (hl : L ≤ atTop.curry l)
    (hd : 0 ≤ P.bottom χ) (hm : 0 ≤ M)
    (hk : Positive.Preparation P χ l atTop N Axial.width K M) :
    let X := Wall.Separation.Patch.Density.point Axial.width (Positive.sample K) (P.bottom χ)
    Heat.Source L (N ∘ Prod.snd) X ∧
      Heat.Source L (N ∘ Prod.snd) (fun z => reverse (X z)) := by
  let X := Wall.Separation.Patch.Density.point Axial.width (Positive.sample K) (P.bottom χ)
  obtain ⟨D,hD,h⟩ := window_price Current.bounded_twist hd
    (Positive.constant_pos _ hm) hn Axial.width_limit (.of_forall Axial.width_pos)
    (hk.window hn (.of_forall Axial.width_pos))
  have hx (z : ℕ × ι) (σ) : 0 ≤ X z σ :=
    mul_nonneg (Real.rpow_nonneg (Axial.width_pos _).le _) (sample_nonneg K _ _ _)
  refine ⟨⟨.of_forall hx,?_⟩,⟨.of_forall (fun z σ => hx z _),?_⟩⟩
  · intro s hs hu
    obtain ⟨B,hB,hb⟩ := paid h hD hs hu
    exact ⟨B,hB,hb.filter_mono hl⟩
  intro s hs hu
  obtain ⟨B,hB,hb⟩ := paid (reverse_price h) hD hs hu
  exact ⟨B,hB,hb.filter_mono hl⟩

theorem mirror_point (X : Reading) (n : ℕ) (σ : SpinConfiguration 2) :
    behind n (reverse X) (reindex (mirror 2 0) σ) =
      X (shift (Pi.single 2 (n:ℤ)) σ) := by
  rw [Heat.behind_eq,Function.comp_apply,reverse]
  refine congrArg X ?_
  funext x
  refine congrArg σ ?_
  change mirror 2 0 ((Pi.single 2 (-(n:ℤ)):Site) + (Normal.axis 2).mirror 0 x) = _
  ext i
  rw [Normal.axis_mirror]
  by_cases hi : i = 2
  · subst i
    simp [Stiffness.Markov.mirror,axisReflection,add_comm]
  simp [Stiffness.Markov.mirror,axisReflection,hi]

theorem transported_slots (hr : Ready Y k m) (hn : Tendsto N l atTop) (hδ : 0 < δ)
    (hm : 2*δ < far m) (hl : L ≤ atTop.curry l) (t : ℝ) (a : Γ) :
    Slots L (N ∘ Prod.snd) (fun z => height t (N z.2)) δ (fun z => transported Y k m t δ z a) := by
  by_cases ha : a = 0
  · subst a
    have hh : Tendsto (N ∘ Prod.snd) L atTop :=
      hn.comp (tendsto_snd.mono_left (hl.trans curry_le_prod))
    refine ⟨_,_,1,Heat.Source.one hh,Heat.Source.one hh,.of_forall fun z σ => ?_⟩
    simp [centered,Pair.source,(transported_zero Y k m t δ z).1,
      (transported_zero Y k m t δ z).2,behind]
  let b : Label Γ := ⟨a,ha⟩
  let d := P.bottom (H.charge b)
  have h₁ := (price_of_preparation hn hl (H.positive b).le (Y b).bound.le
    ((Y b).point.preparation (H.positive b).le)).1
  have h₂ := (price_of_preparation (χ := H.adjoint b) hn hl (by rw [H.equal]; exact (H.positive b).le)
    (Y b).bound.le (Y b).adj).2
  rw [H.equal] at h₂
  refine ⟨_,_,far m ^ (2*d),h₂,h₁,?_⟩
  filter_upwards [translated hr hn hδ hm hl t b] with z hz σ
  dsimp only [Function.comp_apply,centered,Pair.source]
  rw [hz.1,hz.2,mirror_point,Heat.behind_eq,Function.comp_apply,stack,stack,
    neg_add_cancel_left,sub_eq_add_neg,neg_add_cancel_left]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
