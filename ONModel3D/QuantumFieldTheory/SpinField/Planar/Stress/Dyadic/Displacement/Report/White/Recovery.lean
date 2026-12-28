module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Fixed

/-!
# From the full white report to finitely many magnetic readings
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White

open Filter Matrix
open Gaussian (Table Frame)

def Weak (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ a D : ℝ, 0 < a ∧ a < 2 ∧ 0 ≤ D ∧
    ∀ᶠ r : ℕ in atTop, Gaussian.second ν.toMeasure (signal ν (a*T) r) ≤ D

def Compress (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ T a e : ℝ, 0 < T → 0 < a → 0 < e →
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      ∃ (A : Frame (Index r) (Fin m)) (W : Window ν C m r), Reads A W T ∧
        Gaussian.residual ν.toMeasure (signal ν (a*T) r)
          (A.project (signal ν (a*T) r)) ≤ e

theorem finite (hp : Price ν) (hw : Weak ν) (hc : Compress ν)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      ∃ W : Window ν C m r, ∀ q : Table (Index r) → ℝ, Gap.Report.Test q 1 →
        ∃ w : Table (Fin m) → ℝ, Gap.Report.Test w 1 ∧
          (∫ σ, |value ν T r q σ - W.value noise w σ| ∂ν.toMeasure) ≤ d := by
  obtain ⟨p,B,hp',hB,h⟩ := hp (2*T) (by positivity)
  obtain ⟨a,D,ha,ha',hD,h'⟩ := hw T hT
  obtain ⟨e,he,hfit⟩ := Gaussian.fixed hp' hB hD ha ha' hd
  obtain ⟨m,C,hC,hc'⟩ := hc T a e hT ha he
  refine ⟨m,C,hC,?_⟩
  filter_upwards [h,h',hc'] with r h h' hh
  obtain ⟨A,W,hW,hres⟩ := hh
  have hfit' := hfit (μ := ν.toMeasure) A (continuous_signal ν T r)
  have he' (b : ℝ) : Gaussian.dilate b (signal ν T r) = signal ν (b*T) r :=
    dilate ν T b r
  rw [he',he'] at hfit'
  exact ⟨W,fun _ hq => test hW (hfit' h h' hres) hq⟩

theorem singleBox (hs : Predict ν) (hp : Price ν) (hw : Weak ν) (hc : Compress ν) :
    SingleBox ν := by
  intro d hd
  obtain ⟨T,hT,h⟩ := hs (d/2) (by positivity)
  obtain ⟨m,C,hC,he⟩ := finite hp hw hc hT (by positivity : 0 < d^2/8)
  refine ⟨m,C,noise,hC,noise_ac,?_⟩
  filter_upwards [h,he] with r hr hr' X hX hx hb
  obtain ⟨q,hq,hq'⟩ := hr X hX hx hb
  obtain ⟨W,hW⟩ := hr'
  obtain ⟨w,hwe,hw'⟩ := hW q hq
  have hwx : Gap.Report.Test (wall (2*r) X) 1 :=
    ⟨((show IsBoundedObservable X from ⟨hX,1,hb⟩).gibbsAverage _).1,estimate _ hb⟩
  exact ⟨W,w,hwe,combine _ _ _ hwx (value_test hq) (W.value_test noise hwe) hq' hw'⟩

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
