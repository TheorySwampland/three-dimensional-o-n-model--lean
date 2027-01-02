module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Uniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Choose the exponential loss and the cost per measured leg before the later subproduct moment is specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport

open Exchange
open Density.Graph.Measure (Priced)
open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet PowerSeries
open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Meet.Mixing (mean)
open Meet.Weight (start)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m G B k s j : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "p₀" => Profile.sample (fun i => Survey.panel K ((Y) i) mark) U

open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
variable [Nonempty A]

def Shifted {A : Type} [Fintype A] (l : Filter ℕ) (N : ℕ → ℕ) (K : Channel (width m) A)
    (G : ℕ) (mark₀ : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (F : Network.Flow.Frame κ) (b : Book κ) (ρ : Spacing) (α : ℝ) (k : ℕ) : Prop :=
  ∃ D ≥ (1:ℝ), ∃ μ > (0:ℝ), ∃ a ≥ (1:ℝ), ∃ B ≥ (1:ℝ),
    ∀ r ≥ 1, ∀ ε > (0:ℝ), ∃ d : ℕ, ∀ᶠ s in l, ∀ t : F.Tone,
    ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), d ≤ j →
    ∀ w, Ready α t (j-1) w → ∀ v, Position K G j ρ (marks b t j w) v →
      let T := Survey.panel K (Entry.thin m G j) mark₀
      (∀ x, ‖x‖ ≤ 1 → testNorm k 1
        ((T (marks b t j w)).series (Profile.test U s (-(j:ℤ))) x -
         (T v).series (Profile.test U s (-(j:ℤ))) x) ≤ exp (-μ*j)*a^w.card) ∧
      Priced (T v) U s j k r B ε

private theorem previous {D z : ℝ} (hD : 1 ≤ D) (hz : 0 ≤ z) :
    Meet.Weight.start D z + 1 ≤ Meet.Weight.start (D+1) z := by
  apply Nat.succ_le_iff.mpr
  apply Nat.cast_lt (α := ℝ) |>.mp
  have ht := Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hD)
    (add_nonneg zero_le_one hz))
  unfold Meet.Weight.start
  exact lt_of_lt_of_le ht (le_trans (by linarith only [hz]) (Nat.le_ceil _))

omit [DecidableEq κ] in
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 5600 in
theorem shifted (hc : Meet.Mixing.Interior K)
    (hf : Magnet.Correct ν ψ e freq τ) (hζ : 0 < ζ)
    (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Sensors ν ψ e freq τ hc (bits β) q l N)
    (hdata : Exchange.Inputs l N K (bits β) q U) (k : ℕ) :
    Shifted l N K G mark U F b ρ α k := by
  obtain ⟨_,_,_,_,ha,_,_,_⟩ := id hf
  have hm := Nat.one_lt_cast.mp (F.period_gt.trans_eq hr.width_eq)
  obtain ⟨H,hH,hword⟩ := scores ha hc hf hm hr.index hζ hs
  have hfee := fees ha hc hf hm hr.index hζ hs hdata
  obtain ⟨D,hD,σ,hσ,a,ha',he⟩ := uniform ha hc hf hζ hr hs hdata hH hword hfee k
  have ht := Adjust.save (show σ < 4*σ by linarith only [hσ]) (2*exp (4*σ)*a)
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp ht
  refine ⟨D+1,by linarith only [hD],σ,hσ,a,ha',H+1,by linarith only [hH],?_⟩
  intro r h₁ ε hε
  obtain ⟨d,hd⟩ := product hfee hdata.base hH hword k r h₁ hε
  refine ⟨max d d₀,?_⟩
  filter_upwards [he,hd] with s h₀ h₂ t j hj hj' w hw v hv
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hj₀ := (previous hD (F.size_nonneg t)).trans hl
  refine ⟨?_,h₂ j (mem_Icc.mpr ⟨by omega,hu⟩) v hv.record⟩
  intro x hx
  have hj₁ : j-1+1 = j := by omega
  have h := h₀ t (j-1) (mem_Ico.mpr ⟨by omega,by omega⟩) x hx w hw v
  rw [hj₁] at h
  refine (h hv).trans ?_
  have h₃ := hd₀ j (by omega)
  have h₄ : (j:ℝ) = (j-1:ℕ) + (1:ℝ) := by exact_mod_cast hj₁.symm
  rw [show -(4*σ)*((j-1:ℕ):ℝ) = 4*σ + -(4*σ)*j by
      linarith only [congrArg (fun z => 4*σ*z) h₄],exp_add,pow_succ]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h₃
    (pow_nonneg (zero_le_one.trans ha') _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport
end
