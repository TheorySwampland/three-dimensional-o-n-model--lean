module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Shift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exponential cylinder covers the entire sparse observation on the chosen layer. Its complexity remains polynomial in the same logarithmic depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Network
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Book κ} {F : Flow.Frame κ} {m g s j k : ℕ}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {R : ℕ → F.Tone → ℝ}
    {α ε Z C C₀ C₁ C₂ L c H M B σ : ℝ}
    {p : Read.Budget k}
local notation "Y" => fun j => Entry.thin m g j
local notation "T" => fun j => Survey.panel K ((Y) j) mark
local notation "V" => Profile.sample T U
local notation "D" => Profile.test U s (-(j:ℤ))
variable {w : ℕ → ℝ} {d : ℕ → X} {D₀ b₀ : ℕ} {x x' : X}
open Meet (PositiveScale depth window lower_depth)
open Asymptotics

def Laws (K : Channel (width m) A) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (p : Read.Budget k) (x x' : X) (δ : ℝ) : Prop :=
  ∀ h : Baseline U s (-(j:ℤ)), ∀ h' : Baseline U (s+1) (-(j:ℤ)),
    ∀ S ⊆ box (Probe.size (Layout.budget m 1) j),
      Shift K j (table h S x) (table h' S x') p δ

theorem layer (hw : PositiveScale l w) (D₀ b₀ : ℕ) :
    ∃ a : ℕ, ∀ᶠ s in l,
      let j := depth w D₀ s
      ((-(j:ℤ)).natAbs:ℝ) ≤ a*window w s ∧
      box (Probe.size b₀ j) ⊆ box ⌈exp (a*window w s)⌉₊ ∧ j ≤ depth w a s := by
  let a := (b₀+1)*(D₀+1)
  refine ⟨a,?_⟩
  filter_upwards [hw.upper_depth D₀,hw.large] with s hs hw₀
  have hn : 0 ≤ window w s := zero_le_one.trans hw₀
  have he : (depth w D₀ s:ℝ) ≤ a*window w s := by
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ hn)
    change _ ≤ (((b₀+1)*(D₀+1):ℕ):ℝ)
    exact_mod_cast Nat.le_mul_of_pos_left (D₀+1) (Nat.succ_pos b₀)
  refine ⟨by simpa only [Int.natAbs_neg,Int.natAbs_natCast] using he,
    Critical.Cut.box_subset (Nat.ceil_mono (exp_le_exp.mpr ?_)),
    Nat.cast_le (α := ℝ) |>.mp (he.trans (lower_depth w a s))⟩
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) b₀)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (show (b₀:ℝ)*(D₀+1:ℝ) ≤ a by
    exact_mod_cast Nat.mul_le_mul_right (D₀+1) (Nat.le_succ b₀)) hn

set_option maxHeartbeats 1800000 in
theorem sparse (hw : PositiveScale l w) (hs : Sparse l w d K U)
    (D₀ : ℕ) (hC : 0 < C) (hM : 0 < M) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s in l,
      let j := depth w D₀ s
      ∀ y, ‖y‖ ≤ C*w s → ∀ (p : Read.Budget k) (x x' : X),
      p.t • x = d s+y → p.t • x' = y → Laws K U s j p x x' (exp (-M*j)) := by
  obtain ⟨a,ha⟩ := layer hw D₀ (Layout.budget m 1)
  obtain ⟨n,hn⟩ := Read.demand hw D₀ hM
  filter_upwards [hs a (Layout.budget m 1) n C hC] with k hk
  filter_upwards [ha,hn,hk] with s hs₀ h₀ h₁
  intro j y hy p x x' hx hx' h h' S hS I _ V₀ l₀ hl hv f hf
  obtain ⟨hi,hb,hd⟩ := hs₀
  have hh := h₁ (-(j:ℤ)) hi S (hS.trans hb) V₀.prob l₀ (hl.trans hd)
    (hv.widen (Nat.pow_le_pow_left hd _)) f hf y hy
  rw [Read.row_raw,Read.row_raw,table_raw,table_raw,
    Read.shifted (Profile.test_graded U s _ _),Read.shifted (Profile.test_graded U (s+1) _ _),
    hx,hx']
  exact hh.trans h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark
end
