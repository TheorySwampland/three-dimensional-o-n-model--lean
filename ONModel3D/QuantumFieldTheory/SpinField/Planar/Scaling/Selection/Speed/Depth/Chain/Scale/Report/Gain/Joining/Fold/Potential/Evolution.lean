module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Valid

/-! On every schedule solve one fixed physical direction through all orders without changing the underlying series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

set_option maxHeartbeats 900000

structure Evolution (l : Filter ℕ) (R : ℕ → ℕ) (β : Group3 →* Equiv.Perm A)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hh : ∀ s i, Homogeneous (q s i)) (D : Detector A X) (hN : D.sites ⊆ box N)
    (hs : ∀ s, N ≤ S s) (u : ∀ n, Sampling X (n+1))
    (w : Solvers q S X) (r : ℝ) (ξ : X)
    (Y : Fields X q) (F : Laws A X S) (V : Fields X q) (T : Laws A X S) : Prop where
  rate : r ∈ Set.Ico (0:ℝ) 1
  built : ∀ s, Built hc hκ (hq s) u (w s) ξ (Y s) (F s) (V s) (T s)
  stage : ∀ n, Stage l R β hc hκ hq hh D hN hs w r (n+1)
    (forcing hκ hq hc Y F V T (n+1))

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (e : Engine l R β hc hκ hq hh D hN hs w r)

include b in
theorem tame_initial (hx : ‖ξ‖ ≤ 1)
    (hb : ∀ s, Built hc hκ (hq s) u (w s) ξ (Y s) (F s) (V s) (T s)) :
    Tame l R q (following q) (input hκ hq V T 0) := by
  obtain ⟨k,a,hk,h⟩ := (b.stage 0).tame b.built
  refine ⟨k,a,hk,fun K hK => ?_⟩
  obtain ⟨d,hd,h⟩ := h K hK
  refine ⟨d,hd,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  refine ⟨C,hC,h.mono fun s ht x _ i hi => ?_⟩
  rw [Actual.Jet.input,Actual.Jet.point,Actual.Jet.layers,
    ((hb s).initial x).1,((hb s).initial x).2]
  exact ht ξ hx i hi

include b e in
theorem evolution [FiniteDimensional ℝ X] (hr : Update.Ring.Physical ν η)
    (he : Screen ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)
    (hx : ‖ξ‖ ≤ 1) :
    ∃ V T, Evolution l R β hc hκ hq hh D hN hs u w r ξ Y F V T := by
  choose V T hb using fun s => build hc hκ (hq s) u (w s) ξ (Y s) (F s)
  refine ⟨V,T,e.rate,hb,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hv (i : ℕ) (hi : i < n+1) : Tame l R q (following q) (input hκ hq V T i) := by
      cases i with
      | zero => exact tame_initial b hx hb
      | succ i => exact Positive.tame (ih i (by omega)) hb
    have hz (j : ℕ) (hj : j < n+1) :
        ∀ᶠ s in l, ∀ x, ∀ i ≤ 2*R s, Update.Invariant β (layers hκ (hq s) (V s x) j i) := by
      cases j with
      | zero =>
        filter_upwards [(b.stage 0).equations b.built] with s ht x i hi
        rw [layers,((hb s).initial x).1]
        exact ((ht ξ).1 i hi).1
      | succ j =>
        exact (Positive.equations (ih j (by omega)) hb b.built).mono fun _ ht x i hi =>
          ((ht x).1 i hi).1
    refine e.stage (forcing_tame hκ hq hr he ht (fun j _ => (b.stage j).tame b.built) hv) ?_ _
    have h₀ := (eventually_all_finset (range (n+1))).mpr fun j _ =>
      (b.stage j).equations b.built
    have h₁ := (eventually_all_finset (range (n+1))).mpr fun j hj => hz j (mem_range.mp hj)
    filter_upwards [h₀,h₁,e.symmetric] with s h₀ h₁ h₂ x _ i hi
    exact valid hc hκ (hq s) e.respects (Y s x) (F s x) (V s x) (T s x) i (h₂ i)
      (fun j hj => ((h₀ j (mem_range.mpr hj) x).1 i hi.le).1)
      (fun j hj => h₁ j (mem_range.mpr hj) x i hi.le)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
