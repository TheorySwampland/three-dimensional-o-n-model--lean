module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Sixth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse

/-!
# Bounded-complexity approximation before imposing parity
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter

theorem SingleBox.raw (hs : SingleBox ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, ∀ᶠ r : ℕ in atTop, ∀ X : Observable,
      Measurable X → DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ 1) →
      ∃ Y ∈ Fold.polynomial ν n r, moment (3*r) (wall (2*r) X - Y) ≤ d := by
  obtain ⟨γ,c,A,hγ,_,hc,_,hrev⟩ := reverseMoment_of_twist hν ht
  have he : 0 < d/64 := by positivity
  obtain ⟨ε,hε,htrans⟩ := small_transfer hγ hc hrev he
  obtain ⟨m,C,noise,hC,hn,hs'⟩ := hs ε hε
  obtain ⟨n,hpoly⟩ := (Window.eventual_polynomial hν hC m hn he).exists
  refine ⟨n, ?_⟩
  filter_upwards [htrans,hs',eventually_ge_atTop 1] with r hr hwin hr' X hX hx hb
  obtain ⟨W,q,hq,herr⟩ := hwin X hX hx hb
  obtain ⟨Y,hY,he'⟩ := hpoly r hr' W q hq
  have hw := W.value_test noise hq
  have hv : IsBoundedObservable (W.value noise q) := ⟨hw.1,1,hw.2⟩
  have hwall : IsBoundedObservable (wall (2*r) X) :=
    (show IsBoundedObservable X from ⟨hX,1,hb⟩).gibbsAverage _
  have hsupp : DependsOn (wall (2*r) X) (box (3*r) : Set Site) :=
    dependsOn_box_mono (by omega)
      (support hX (by omega : 0 < 2*r) (dependsOn_box_mono (by omega) hx))
  have hgap : moment (3*r) (wall (2*r) X - W.value noise q) ≤ d/64 := by
    refine hr _ (hwall.sub hv).1 ?_ ?_ herr
    · intro σ τ h
      simp only [Pi.sub_apply, hsupp h, W.value_dependsOn noise q h]
    · intro σ
      exact (abs_sub _ _).trans ((add_le_add (estimate (2*r) hb σ) (hw.2 σ)).trans_eq
        one_add_one_eq_two)
  refine ⟨Y,hY,(through hwall hv (Expansion.bounded hY) (3*r)).trans ?_⟩
  linarith only [hgap,he']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
