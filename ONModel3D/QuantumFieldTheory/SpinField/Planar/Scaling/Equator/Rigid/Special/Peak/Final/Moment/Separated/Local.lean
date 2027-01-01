module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common Hölder estimate at either leg follows from the same radial decay bound. This allows the two apertures to be chosen independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}
variable {a p α δ t E T U V H : ℝ}
open Asymmetric (vacuum)
open Source.Expansion renaming raw → rawValue
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Tail.Remove (Observer Watch)
open Source.Lattice (siteAt)
open Asymmetric (Decay)
variable {G : Primitive.Control} {S : Shell F.ν B G} {l q m σ : ℝ}
    {ω : Point 2 → ℝ} {c : Point 2}

def Restored (F : Frame) {B : ℝ} {G : Primitive.Control} (S : Shell F.ν B G)
    (W : Source.Lattice.Window) (a l L δ r : ℝ) :=
  ∀ b ∈ Ioc (0:ℝ) 1, b*r^3 ≤ 1 →
    ∀ z f ω, PositiveSource f B →
      (∀ y, dist y (F.position z) ≤ r/10^5 → f y ≤ b) →
      (∀ y, dist y (F.position z) ≤ 1 →
        |f y-f (F.position z)| ≤ b*dist y (F.position z)^S.σ) →
      ∀ H ≥ (1:ℝ), |F.correction 1 z ω| ≤ H*a → ∀ u ∈ Icc l W.u,
        Paid (F.region z (r/10^7)) (F.site f)
          (F.insert u z f ω - F.mask (r/10^8) z f (shift z F.A)) (L*H*a*b*r^δ)

variable {W : Source.Lattice.Window}

theorem replacement (hc : Stage F S z f c A a H r δ p J K C D T L)
    (hr : Restored F S W a l L δ r) (hf : Decay S.σ A c f)
    (hj : j = 0 ∨ j = z) (hu : u ∈ Icc l W.u) (hω : |F.correction 1 j ω| ≤ H*a) :
    Replaced F f j (F.insert u j f ω) A a H r δ L := by
  have hh := hc.sector.local_at hc.unit hf hj
  have hJ : 1 ≤ J := le_trans (by norm_num) hc.base.ratio
  have ha := hc.base.far.trans (div_le_self (zero_le_one.trans hc.base.layout.one) hJ)
  obtain ⟨hb,hb'⟩ := tiny hc.unit hc.base.layout.one ha
  exact hr _ hb hb' j f ω hc.base.sparse.source hh.1 hh.2 H hc.size hω u hu

theorem read_stage (hc : Stage F S z f c A a H r δ p J K C D T L)
    (hr : Restored F S W a l L δ r) (hf : Decay S.σ A c f)
    (h₀ : |F.correction 1 0 ω| ≤ H*a) (hz : |F.correction 1 z ω| ≤ H*a)
    (hu : u ∈ Icc l W.u) (hv : v ∈ Icc l W.u) :
    |F.mean f (F.insert u 0 f ω * F.insert v z f ω) - vacuum F z| ≤
      combined T S.P.A D J K S.D L * (32*A)^(C+2)*a^2*H^2*r^(-7-δ) :=
  hc.bound (replacement hc hr hf (Or.inl rfl) hu h₀) (replacement hc hr hf (Or.inr rfl) hv hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
