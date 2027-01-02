module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Perturb.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Refinement.Moving
import Mathlib.Tactic.Linarith

/-! Evaluate an altered finite program at the shifted chart. The coefficient comparison uses the argument series on the whole program and on the magnetic output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb

open Network Real Filter Finset WordJet PowerSeries
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Margin)
open Contact (Words Initial Valid Controlled Realization fill code)
open Cut.Program (gain gain_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone} {r : Realization b t} {f g : Words t → Direction}
    {j k L : ℕ} {K A B H M δ c σ ε : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {s : ℕ} {x : X} {T : FormalMultilinearSeries ℝ X X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ} {D : ℝ} {R : ℕ → F.Tone → ℝ}

open Rebase (price probeAt)
open Contact (probe fraction)
open Meet.Weight (start)

variable {q : ℕ} {η η' : ℝ}

open Magnetic.Word.Layer (chart load)
variable {r₀ : ℕ → F.Tone → ℝ} {C₀ β μ : ℝ} {w : ℕ → ℝ} {a : Arm.Rate}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {z : ℕ → Table.Map F.Tone} {U : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}

def Response (p : ℕ → ℕ → List Signal.Mark → X → Direction) (b : Book κ) (ε β : ℝ)
    (U : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)) (s j : ℕ) (t : F.Tone)
    (k : ℕ) (η μ σ : ℝ) : Prop :=
  ∀ T : FormalMultilinearSeries ℝ X X, T 0 = 0 → price T k ≤ exp (η*j) →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ g : Words t → Direction,
    (∀ w, Ready ε t j w → testNorm k 1 (probeAt b p s j t T x w-g w) ≤ exp (-(4*σ)*j)) →
    ∀ q ≤ k, |coeff q ((code b t).finish C (fill b t g)) -
      load F β t * (U s).comp T q (fun _ => x) t| ≤ 2*exp (-μ*j)

variable (h : Contact.Ordinary l F b P N p R ε D K c)
    (hp : ∀ s j w, Arm.Graded (p s j w))
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val) (hm : Margin ε b.inner b.outer)
    (hσ : 0 < σ) (hc : 4*σ ≤ c)
include h hp hA hB hm hσ hc

set_option maxHeartbeats 1400000 in
theorem response
    (hs : Arm.Stage l F P N (Short.read b.unit b.base b.left b.right p) r₀ a C₀ H)
    (hr : Meet.Weight.Room l w P N)
    (hm' : Layer.Matches l (chart F) P N
      (Layer.weigh F β (Arm.layers (Short.read b.unit b.base b.left b.right p))) v C₀)
    (hz : Layer.Records l F β P r₀ z) (k : ℕ) :
    ∃ D' ≥ (1:ℝ), ∃ η > (0:ℝ), ∃ μ > (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start D' (F.size t)) (N s),
        Response p b ε β (Magnetic.raw (chart F) z P N v) s j t k η μ σ := by
  obtain ⟨D₁,h₁,η,hη,hh⟩ := uniform h hp hA hB hm hσ hc k
  obtain ⟨D₂,h₂,μ,hμ,he⟩ := Refinement.moving hs hr hm' hz k
  refine ⟨max D₁ D₂,h₁.trans (le_max_left ..),min η μ,lt_min hη hμ,
    min (σ/2) μ,lt_min (half_pos hσ) hμ,?_⟩
  filter_upwards [hh,he] with s h₀ h₃ t ht j hj T hT hprice x hx g hg q hq
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have ha := (h₀ t ht j (mem_Icc.mpr
    ⟨(Layer.later (F.size_nonneg t) (le_max_left ..)).trans hl,hu⟩) q hq).mono
    (min_le_left η μ) T hT hprice x hx g hg
  have hb := h₃ t ht j (mem_Icc.mpr
    ⟨(Layer.later (F.size_nonneg t) (le_max_right ..)).trans hl,hu⟩) T hT
    (hprice.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg j)))) x hx q hq
  rw [abs_sub_comm] at ha
  rw [two_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (ha.trans ?_) (hb.trans ?_))
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..))
      (Nat.cast_nonneg _))
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..))
    (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb
end
