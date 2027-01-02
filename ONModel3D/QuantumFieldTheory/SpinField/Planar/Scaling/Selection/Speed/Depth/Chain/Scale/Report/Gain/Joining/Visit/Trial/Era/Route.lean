module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Control

/-! Recover both certificates at the selected central cut and apply the measured column bound at every order for every insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Critical Filter MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline late table)
open Relay.Clock (Fund Budget)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open Relay.Record (Row signal)
open Relay.Epoch.Physical (Sample)
open Lag.Axis (scale field)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [DecidableEq κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n L L₀ n₀ D d l k P s t₀ : ℕ} {R ρ : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C b₀ ε G Z D₀ σ β H A₂ τ ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l 2 σ}

variable {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {ψ : RealTest} {g₀ : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}
    {lab : Fin 2 → A × Tag.Bits → ℝ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}
    {hbase : ∀ i t, Baseline U i t} {z : ℕ × ℕ}
    {α : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)}
    {x : X}

local notation "r₀" => scale F (0+n*F.long) (Prod.snd z)
local notation "Q₀" => table (U := U) (hbase (Prod.fst z) (-((Prod.snd z:ℕ):ℤ)))
  (Layout.domain m (Prod.snd z)) x
local notation "Y₀" => field F b (fun s j u => Lag.insertMarked lab U s j u (V s j))
local notation "q₁" => q (Prod.fst z) (-((Prod.snd z:ℕ):ℤ))
local notation "q₀" => q (Prod.fst z) (-((Prod.snd z:ℕ):ℤ)+1)

theorem certify
    (hs : Sample (U := U) hν b e R B A₀ C b₀ n₀ L₀ ψ g₀ ξ τ₀ hc γ q θ η hbase z α W)
    (ht : Schedule a t m d z.2 G Z H A₂)
    (hres : Relative.Resolution ν z.2 N n₀ θ) (hD : TreeJet.Layout.budget m N ≤ D)
    (h : Context K N z.2 B n 0 R ρ F b ε r₀)
    (hp : ‖(0:Site)‖ ≤ width m) (hC : 0 ≤ C) (hZ : 1 ≤ Z) (hz : Z ≤ D₀)
    (hG : 0 ≤ G) (hg : G ≤ D₀) (hβ : 0 < β) (hB : 1 < B)
    (hσ : 0 < σ) (hH : 0 ≤ H) (hl : 2 ≤ l)
    (hd : 4*N+8 ≤ d) (hall : G * ((z.2:ℝ)^(4*N+8))^(-β) ≤ a.η/2)
    (hcut : Lag.Band.Cut F d z.2 0 n) (hm : F.period = width m)
    (he : Epoch.Evidence K a.u D z.2 k σ t.c A₂ Q₀)
    (hm' : Live.Chosen (Live.half a) hν h hp α Q₀ lab U z.1 x k P Z G β σ H A₂ τ q₁ q₀)
    (hc₀ : TreeJet.Consistent U z.1 (-(z.2:ℤ)))
    (hv : ∀ y : X, ‖y‖ ≤ 1 → Epoch.Returns Q₀ k (V z.1 z.2 x y) σ
      (1+a.u.l*H) (Record.accuracy m σ))
    (hy : ∀ y : X, ‖y‖ ≤ 1 → MeasuredLevels n z.2 k F (Y₀ z.1 x y) σ) :
    Nonempty (Certified (U := U) (s := z.1) a t hν h α e (hbase z.1 (-(z.2:ℤ))) lab V x
      d D n₀ P θ Z G β H A₂ τ q₁ q₀ ht.timely.1) := by
  obtain ⟨hr,hr',hn,_,_⟩ := Record.step_bounds hm h.plan.ratio hcut
  have hj : 1 ≤ (z.2:ℝ) := Nat.one_le_cast.mpr ht.timely.1
  have hab : G * ((z.2:ℝ)^d)^(-β) ≤ a.η/2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (pow_pos (zero_lt_one.trans_le hj) _) (pow_le_pow_right₀ hj hd) (neg_nonpos.mpr hβ.le)) hG).trans hall
  obtain ⟨g,f₁,g₁,c,c₁,hrow,hL,hvol,hlo⟩ :=
    Live.route (a := a) (t := t) hs h hp x hC hZ hz ht.timely hres hD he hm'
      hG hg hβ hab hB hr hn
  refine ⟨⟨g,f₁,g₁,hp,he,c,c₁,hrow,hL,hvol,hlo,hv,hy,?_⟩⟩
  have hlen : z.2 + n ≤ l*z.2 := by
    have he₀ := Nat.mul_le_mul_right z.2 hl
    have hn₀ := hcut.length
    omega
  intro y by'
  exact control (E := U) (V := V) (y := y) (t := t) (hj := ht.timely.1)
    c c₁ hrow hc₀ hH hσ he.outer ht hlen hr' hvol (hv y by') (hy y by')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
