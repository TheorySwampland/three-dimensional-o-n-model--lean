module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Tail

/-! Permit source perturbations with polynomial decay
beyond the positions and scales of the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)

structure Wide (L : ℝ) (c x : Point 2) (f : Point 2 → ℝ) : Prop where
  compact : HasCompactSupport f
  bounded : ∀ y, |f y| ≤ 1
  smooth : ∀ y z, |f y - f z| ≤ dist y z ^ (1/8:ℝ)
  decay : ∀ y, 2*(depth x*L*depth c)^4 ≤ ‖y‖ → f y ≤ ‖y‖^(-(17/4:ℝ))
  variation : ∀ y, 2*(depth x*L*depth c)^4 ≤ ‖y‖ → ∀ z, dist z y ≤ 1 →
    |f z - f y| ≤ ‖y‖^(-(17/4:ℝ))*dist z y^(1/8:ℝ)

def LongTail {ν : Construction.Mesh.Grid.Law} {A : ℝ} {g : Primitive.Control} (S : Shell ν A g) :=
  ∃ α > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e₀,
    ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ N : ℝ,
      ∀ (F : Frame) (h : ν = F.ν) (w : Window) (M a q l d : ℝ), N ≤ M →
        Packet F (h ▸ S) w M a q p D l → d ∈ Icc 0 (e*M) → exp (50*d) ≤ w.f →
        w.L ≤ exp (e*M) → w.u ≤ e → w.u ≤ e*w.a →
        ∀ ρ L c x, Range 1 ρ L c x d → ∀ ω f, Shape 1 ρ L c ω → Wide L c x f →
          0 ≤ f → ∀ η ∈ Icc (0:ℝ) 1, ∀ ω' : Point 2 → ℝ, (∀ y, |ω' y - ω y| ≤ 1) →
            ∀ R ≥ K*(depth x*L*depth c)^C, ∀ J : Site → ℝ, (∀ z, |J z| ≤ 1) →
            (∀ z, J z ≠ 0 → R ≤ ‖F.position z‖) →
            ∀ i,
              |∑ z ∈ box (F.extent w.L), J z * Source.Insertion.coefficient F w.a w.L i z *
                F.pair w.u w.v z (F.source (cut w.f) ω + η • f) ω'| ≤
                  K * a^2 * R^(-α)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
