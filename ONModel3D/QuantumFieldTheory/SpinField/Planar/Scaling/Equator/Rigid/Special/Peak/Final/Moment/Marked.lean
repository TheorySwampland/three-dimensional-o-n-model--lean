module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Direction.Read

/-! Both endpoint calibration terms on the same physical visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)

def Marked {ν : Construction.Mesh.Grid.Law} {B : ℝ} {G : Primitive.Control} (Y : Shell ν B G) :=
  ∃ β > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e,
    ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ N : ℝ,
      ∀ (F : Frame) (h : ν = F.ν) (w : Window) (M a q l m : ℝ),
        N ≤ M → 5 ≤ m → Packet F (h ▸ Y) w M a q p D l →
        Widths w G Y.μ e m M → Drift F M a p D →
        ∀ ρ L c x, Range 1 ρ L c x m →
          ∀ ω g, Shape 1 ρ L c ω → Test 1 x g →
          ∀ J, (∀ z, |J z| ≤ 1) → ∀ i,
            let y := endpoint F w a (F.source (cut w.f) ω) ω g J i
            |y| ≤ K * ρ^(11/5:ℝ) * L^C * depth c^(-3-β) ∧
            |y| ≤ K * ρ^(11/5:ℝ) * (L*depth c)^C * depth x^(-(5/2:ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
