module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Record the measurements needed at one shell. The amplitude controls the start of the core transfer but never changes its exponent. -/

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

variable {Q β : ℝ} {W : Source.Lattice.Window}

structure Stage (F : Frame) {B : ℝ} {G : Primitive.Control} (S : Shell F.ν B G)
    (z : Site) (f : Point 2 → ℝ) (c : Point 2) (A a H r δ p J K C D T L : ℝ) : Prop where
  sector : Sector F c z r
  base : Core F z (siteAt F c) f (32*A) B C D J K r p
  transfer : Gap.Compact.ProductControl F.ν T
  cost : 0 < T
  scalar : IsScalarProbe F.A
  boxes : Holes F z (hole r) (a*r^(-3+2*δ))
  unit : 1 ≤ A
  amplitude : 0 < a
  size : 1 ≤ H
  high : 0 ≤ L
  exponent : δ ∈ Ioc (0:ℝ) (1/30)
  gain : 1+6*δ ≤ p
  coupling : F.Pairing f z (r/10^7) (r/10^7) S.D
  mask : ∀ j, Paid (F.region j (r/10^7)) (F.site f)
    (F.mask (hole r) j f (shift j F.A)) (S.P.A*(a*r^(-3+2*δ)))

def Replaced (F : Frame) (f : Point 2 → ℝ) (j : Site) (X : Observable)
    (A a H r δ L : ℝ) :=
  Paid (F.region j (r/10^7)) (F.site f)
    (X - F.mask (hole r) j f (shift j F.A)) (L*H*a*(32*A*r^(-(17/4:ℝ)))*r^δ)

theorem Stage.bound (h : Stage F S z f c A a H r δ p J K C D T L)
    (hx : Replaced F f 0 X A a H r δ L) (hy : Replaced F f z Y A a H r δ L) :
    |F.mean f (X*Y)-vacuum F z| ≤ combined T S.P.A D J K S.D L *
      (32*A)^(C+2)*a^2*H^2*r^(-7-δ) := by
  have h₀ : shift 0 F.A = F.A := by
    funext σ
    exact congrArg F.A (funext fun i => congrArg σ (zero_add i))
  have hu := h.mask 0
  unfold Replaced at hx hy
  rw [h₀] at hx hu
  exact unscaled h.base h.cost h.transfer h.scalar h.boxes S.P.wall h.coupling
    S.separate.pos.le h.high h.amplitude h.size h.exponent h.gain hu (h.mask z) hx hy

theorem stage (h : Packet F S W M a q β Q l) (hs : Sector F c z r)
    (hc : Core F z (siteAt F c) f (32*A) B C D J K r p)
    (hT : Gap.Compact.ProductControl F.ν T) (ht : 0 < T) (ha : 1 ≤ A) (hH : 1 ≤ H)
    (hL : 0 ≤ L) (hδ : δ ∈ Ioc (0:ℝ) (1/30)) (hp : 1+6*δ ≤ p)
    (hn : (S.N:ℝ) ≤ exp F.t) (hr : r ≤ 4*W.L) (hq : β ≤ δ) (hg : G.cost*10^33 ≤ r^δ) :
    Stage F S z f c A a H r δ p J K C D T L := by
  obtain ⟨_,h₀,_⟩ := h.common
  have h₁ : exp (-(G.c*M)) ≤ 1/100000 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by linarith only [hs.size] :
      (100000:ℝ) ≤ r) ((hr.trans h.large).trans
        (exp_le_exp.mpr (by linarith only [mul_nonneg G.rate.le h.depth]))))
  have hh := of_watch (watch h hs hr hq hg h₁) h.slice.size hs.layout
  exact ⟨hs,hc,hT,ht,⟨hh.bounded,⟨_,hh.support⟩,h.primitive.scalar.invariant⟩,hh,ha,h.slice.size,
    hH,hL,hδ,hp,Fee.pair h hc.sparse.source hn (by linarith only [hs.size]) hs.apart,
    hh.paid h₀.ready hc.sparse.source hs.size⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
