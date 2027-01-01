module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Case
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both endpoints will use the same one-sided estimate, with the arguments of the source and correction translated together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}

def OneSide (F : Frame) (w : Window)
    (B σ K C δ a l : ℝ) : Prop :=
  ∀ A ≥ (1:ℝ), ∀ c f ω, PositiveSource f B → Decay σ A c f →
    ∀ z, let k := ‖F.position z‖
         k ∈ Icc (10^10:ℝ) (4*w.L) →
         ∀ H ≥ (1:ℝ), |F.correction 1 0 ω| ≤ H*a → |F.correction 1 z ω| ≤ H*a →
         ∀ v ∈ Icc l w.u, k*(depth c)^(-(17/4:ℝ))*|cov F f (F.point 0) (leg F a v z f ω)| ≤
           K*A^C*H*radial (depth c) (depth (F.position z-c)) k δ

def Far (F : Frame) (w : Window) (B σ K C δ a l : ℝ) :=
  ∀ A ≥ (1:ℝ), ∀ c f ω, PositiveSource f B → Decay σ A c f →
    ∀ z, ‖F.position z‖ ∈ Icc (K*A^C*depth c) (4*w.L) →
      ∀ H ≥ (1:ℝ), |F.correction 1 0 ω| ≤ H*a → |F.correction 1 z ω| ≤ H*a →
        ∀ u ∈ Icc l w.u, ∀ v ∈ Icc l w.u,
          Asymmetric.Reading F z a u v f ω K A C H (depth c) ‖F.position z‖ δ

theorem axis (h : Fee.Stage F S w M a q p D l b U δ)
    (ht : 1 ≤ T) (hl : ∀ A ≥ (1:ℝ), Fee.bound S b A ≤ T*A)
    (hw : 10^10 ≤ W) (hg : ∀ r ≥ W, G.cost*10^33 ≤ r^δ)
    (hK : 1 ≤ K) (hC : 1 ≤ C) (hδ : δ ∈ Ioc (0:ℝ) (1/100))
    (he : Far F w B S.σ K C δ a l) :
    OneSide F w B S.σ (fee S b U δ T W*K^2) (4+2*C) δ a l := by
  intro A ha c f ω hf hd z k hk H hh h₀ hc v hv
  refine at_mark h hf hh hc hv hd ha hk.1 hk.2 ht (hl _ ha) hw hg hK hC hδ (fun hr => ?_)
  exact (he A ha c f ω hf hd z ⟨hr,hk.2⟩ H hh h₀ hc v hv v hv).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
