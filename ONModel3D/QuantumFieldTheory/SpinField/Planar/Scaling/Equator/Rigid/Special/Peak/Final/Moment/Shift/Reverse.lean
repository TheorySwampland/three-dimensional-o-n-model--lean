module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shift.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Seed

/-! Reverse the marked and unmarked pair without altering the source compensation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub shift_smul)
open Kernel.Joint (pull)
open Asymmetric (Decay vacuum)
open Source.Cloud (leg)
open Source.Insertion (cov)

namespace Shift

variable {F : Frame} {f ω : Point 2 → ℝ} {c : Point 2} {B A σ : ℝ} {X Y : Observable}

theorem mark (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : PositiveSource f B)
    (j : Site) (a u : ℝ) (ω : Point 2 → ℝ) :
    cov F f (leg F a u 0 f ω) (F.point (F.position j)) =
      cov F (pull F j f) (F.point 0) (leg F a u (-j) (pull F j f) (pull F j ω)) := by
  have h₁ := insert F j (-j) u f ω
  rw [neg_add_cancel] at h₁
  have hb := Frame.insert_bounded hρ hA (Kernel.Joint.source hf F j).toCompactSource
  have he := covariant hν hρ hf j (Source.Insertion.point_bounded hρ 0)
    ((hb u (-j) (pull F j ω)).smul a⁻¹)
  rw [shift_smul,← h₁,Frame.point_at,Source.Insertion.cov_comm] at he
  exact he

theorem reverse (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : PositiveSource f B)
    {j : Site} {a u v K C H d R δ : ℝ}
    (h : Asymmetric.Reading F (-j) a v u (pull F j f) (pull F j ω) K A C H d R δ) :
    |F.pair u v j f ω - vacuum F j| ≤ K*A^C*a^2*H^2*d^(-3+δ)*R^(-4-8*δ) ∧
      |cov F f (leg F a u 0 f ω) (F.point (F.position j))| ≤ K*A^C*H*d^(1+10*δ)*R^(-4-8*δ) := by
  rw [pair hν hρ hA hf,← symmetric hν hA j,mark hν hρ hA hf]
  exact ⟨h.1,h.2.1⟩

end Shift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
