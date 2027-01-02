module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Certified
import Mathlib.Tactic.Positivity

/-! Compare every measured arm directly with the original pair before changing either magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline Measured late table)
open Relay.Clock (Fund Budget)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open PowerSeries (coeff)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N J j B n L L₀ Lmin n₀ D C l k s T : ℕ} {R ρ r : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C₀ b₀ ε G Z D₀ σ β H A₂ M ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {p : Site} {a : Fund ν b D₀ A₀ C₀ b₀ B} {t : Budget a.u k l 2 σ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}

variable {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {h : Context K N J B n p R ρ F b ε r} {α : Sensor A 0 L}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}
    {Q : TreeJet.Model (↥(Layout.domain m J) → A)}
    {lab : Fin 2 → A → ℝ} {x y : X} {hl : j^2 ≤ J^2} {hj : 1 ≤ J}

open Trace.Dilate (Certified)
open TreeJet (report)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

variable {I : Type} [Fintype I] {T₀ : TreeJet.Kernel (↥(Layout.domain m J) → A) I}
    {v : I → Direction} {Y₀ : Direction} {E₁ W δ E₂ H₀ M₀ : ℝ} {d m₁ M₁ : ℕ} {t₁ : ℤ}
    (c : Certified a t hν h α e Q lab U V s j hl x C D n₀ θ Z G β H A₂ M hj)
    {O O₀ : (↥(Layout.domain m J) → A) → Direction}

local notation "S₁" => h.system Q c.f₁ c.g₁
local notation "Z₁" => Layout.height R (Layout.level F.ratio r n)
local notation "U₁" => (StatisticalMechanics.move p (box Z₁) : Set Site)
local notation "K₁" => t.fee (Arm.test σ k J) J hj
local notation "H₁" => exp (heightPrice a C l * j)

theorem original_arm
    (ho : Rated S₁ K₁ (h.plan.panel h.interior α n) 1 k (price K₁ 1) 1)
    (hf : Reserve F a t C j J d m₁ E₁ E₂ W M₀)
    (hB : 1 ≤ B) (hn : n ≤ J) (hl₀ : J+n ≤ l*J)
    (hM : request C 1 B ≤ M₁) (hm : m₁ ≤ n)
    (he : Agrees Q k U₁ H₁ (exp (-((M₁:ℝ)+1)*j)) O O₀) :
    ∀ i < m₁, ∀ z q, q ≤ k →
      |arm S₁ B (remove Q O₀) n i z q - arm S₁ B (remove Q O) n i z q| ≤ exp (-((1:ℕ):ℝ)*j) := by
  have hj₁ : 1 ≤ exp J := Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)
  have hh : 1 ≤ exp (2*J) := Real.one_le_exp_iff.mpr (by positivity)
  have hp := t.paid (Arm.test σ k J) hj (hf.fund.price_le 1 hj₁) hh
  have hu := Set.compl_subset_compl.mp (zone h).1
  have hz := ((h.plan.before h.interior α (le_refl n)).trans
    (Finset.coe_subset.mpr Layout.nested)).trans hu
  have ht := Real.one_le_exp_iff.mpr
    (mul_nonneg (testPrice_nonneg a C l) (Nat.cast_nonneg (α := ℝ) j))
  have hd : n ≤ l*J := by omega
  intro i hi z q hq
  exact replace c.measured.route hf.period.1 hf.period.2.le rfl rfl ho hp hf.mass hd hn
    ((Nat.succ_le_of_lt hi).trans hm) hz ht (testPrice_eq a l hf.length).le
    (Nat.one_le_cast.mpr hB) hf.card hf.length hM
    (reverse (relax he) (template_price a C l j)) z hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
