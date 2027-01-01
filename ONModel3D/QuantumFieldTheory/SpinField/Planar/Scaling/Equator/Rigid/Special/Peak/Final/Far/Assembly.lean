module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Stretch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Scale.Select
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the physical sensor, scalar counterterm and prediction with the same fixed chart constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open Source.Lattice (Units scalePrice stretch lengthCost sourcePrice fieldCost chartDecay)
open Equator.Quiet.Profile.Insertion (cut cut_mem Edge)
variable {c y p₀ : Point 2} {σ m : ℝ}

open Equator.Quiet.Profile.Transport
variable {S₀ : Schedule ν B} {n k₀ : ℕ} {W₀ : Lattice.Window}
    {B₀ C₀ D₀ R₀ E : ℝ}

structure Weights (S₀ : Schedule ν B) (n : ℕ) (b A ε J B₀ C₀ D₀ : ℝ) : Prop where
  choose : Scale.Choice S₀ n b A ε 1 (B₀^2+1) 1 J
  price : Control ν B₀ C₀ D₀
  tiny : 10*ε ≤ 1/1000
  counter : 0 ≤ S₀.D

def Assembly (S₀ : Schedule ν B) (n k₀ : ℕ) (b J R₀ : ℝ) (F : Frame) (w : Lattice.Window)
    (a q x : ℝ) :=
  Scale.Fit S₀ n F w b a q x J ∧ R₀ ≤ exp F.t ∧
    k₀ ≤ Gradient.radius F ∧ 2*S₀.P.U*F.ρ ≤ w.v

theorem magnetic_input (h : Assembly S n k₀ b J R₀ F W₀ a q x)
    (hc : Gradient.Value F.ν B C k₀) (hy : ‖y‖ ≤ F.ρ) :
    Input F S.P (F.point y) 3 (3/4) (2*S.P.U) C S.P.K := by
  obtain ⟨hf,_,hk,hu⟩ := h
  have hp := hf.prepared
  have hh : F.Ready S.P (2*S.P.U*F.ρ) :=
    ⟨hp.time,hp.smooth,hp.fine,
      mul_le_mul_of_nonneg_right (by linarith only [S.P.spin.size]) hp.smooth.le,
      by linarith only [hu,hp.small]⟩
  exact Gradient.point_input hh hc le_rfl hk hy

theorem Weights.in_field (h : Weights S₀ n b A ε J B₀ C₀ D₀) : B₀^2 + 1 ≤ B := by
  have hh := h.choose.high
  have h₀ : 0 ≤ 2*(B₀^2+1) := by positivity
  exact le_trans (by linarith only [h₀]) ((le_mul_of_one_le_right h₀
    (one_le_rpow (by norm_num) (by norm_num))).trans hh)

set_option maxHeartbeats 1200000 in
theorem Weights.estimate (h : Weights S₀ n b A ε J B₀ C₀ D₀) :
    ∃ R₀ ≥ (10^6:ℝ), ∃ k₀ : ℕ, ∀ᶠ R in atTop,
      ∀ {F : Frame}, F.ν = ν → ∀ {w : Lattice.Window} {a q x M t σ L K : ℝ} {y c : Point 2}
        {z : Site}, Assembly S₀ n k₀ b J R₀ F w a q x →
        Remove.Watch F a R ε → ‖F.position z‖ = R → w.v ≤ R^(-A) →
        ‖y‖ ≤ F.ρ → ‖c‖ ≤ 2 → Units t σ 0 0 K → 0 ≤ t → 1 ≤ L →
        K ≤ R^(1/1000:ℝ) → 8*log R ≤ M/2 →
        (∀ r : ℝ, |r| ≤ M/2 → |F.coefficient 1 r| ≤ S₀.D*a*exp ((ε/8)*|r|)) →
        |cov F (field F L t σ c) (F.point y)
          (Cloud.leg F a w.u z (field F L t σ c) (length t σ c))| ≤ R^(-(25/8:ℝ)) := by
  obtain ⟨C,k₀,hc⟩ := Gradient.value S₀.P.free S₀.field
  have e := h.choose
  obtain ⟨K₁,h₁,H,p,ha,ho,hp⟩ := e.prices
  obtain ⟨T,_,hd⟩ := decay S₀.P.free B S₀.P.A S₀.N h₁ e.thin
  refine ⟨max T (10^6),le_max_right ..,k₀,?_⟩
  filter_upwards [cheap_atTop B₀ C₀ D₀,quote S₀ e.cost e.positive e.order e.room e.thin
    (2*S₀.P.U) C,Remove.small e.thin hp S₀.P.A K₁ S₀.N H S₀.M,
    Far.interpolation (show 10*ε ∈ Ioc (0:ℝ) (1/1000) from
      ⟨mul_pos (by norm_num) e.thin.1,h.tiny⟩) A,
    eventually_ge_atTop J,eventually_ge_atTop T,eventually_ge_atTop (10^8:ℝ)]
    with R hr hq hs hi hJ hT hR
  intro F hF w a q x M t σ L K y c z hf hw hz hv hy h₂ hu ht hl hk hm hh
  subst ν
  have hc' : Chart F B₀ C₀ D₀ K R t σ L c := ⟨S₀.P.free,h.price,hr,hk,hu,ht,hl,h₂⟩
  have hg := hf.1
  have hj := hg.prepared
  have h₀ : Stage F (Scale.stretch S₀ (R^ε)) z (length t σ c) a w.v q x b w.u w.v R ε :=
    ⟨hg.slice,⟨hj.time,hj.smooth,hj.fine,hj.room,hj.small⟩,hg.slow,hg.smooth,hg.left,
      ⟨le_rfl,hg.right⟩,e.tiny,hz,hR,hc'.correction hz hg.slice.size e.thin.1 hm h.counter hh,
      ⟨n,e.pair,hg.time⟩,hw,hq.scalar,hg.fine,hg.size,e.bounded,e.thin.1,
      ⟨K₁,h₁,H,p,J,ha,ho,hJ,hg.outer,hs⟩⟩
  have o : Opening F (Scale.stretch S₀ (R^ε)) z (length t σ c) (F.point y)
      a w.v q x b w.u R ε (2*S₀.P.U) C A :=
    ⟨h₀,hq,magnetic_input (S := S₀) hf hc hy,hf.2.2.2,hv⟩
  have h₃ : 1 ≤ (Scale.stretch S₀ (R^ε)).H :=
    le_trans (by linarith only [sq_nonneg B₀]) e.holder
  exact (hc'.patch hz h.in_field h₃ h₀.aperture.2).price o hd ha h₁ hT hf.2.1 hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
