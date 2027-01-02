module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Scale

/-! Apply the unshifted width estimate on every translate needed by the much smaller path scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg average)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Toll (evaluate)
open Magnetic.Word.Observation (scalar record Charge Budget)
open Meet.Reading (project)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s s' k : ℕ} {x x' : X}
    {M ε η α δ H : ℝ} {d N : ℕ}
open Filter Asymptotics Real
open Meet (PositiveScale depth window)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Topology

variable {l : Filter ℕ} {w a : ℕ → ℝ} {D C r : ℕ} {v : Site} {u : ℕ → X}
    {R : ℝ}

def Portable (U : ℤ → Reference.Expansion ℕ A X) (s B j k : ℕ) (ε : ℝ) :=
  ∀ i : ℤ, i.natAbs ≤ B*j → ∀ x : X, ‖x‖ ≤ 1 →
    ∀ S ⊆ box (Probe.size B j), ∀ v : Site, ‖v‖ ≤ exp (B*(j:ℝ)) →
      ∀ f : (↥S → A) → ℝ, (∀ y, |f y| ≤ 1) →
        |WordJet.read k (Profile.test U s i f x) -
          WordJet.read k (Profile.test U s i (offset v f) x)| ≤ ε

theorem portable (hw : PositiveScale l w) (ha : PositiveScale l a)
    (h : ∀ᶠ s in l, w s ≤ a s) (hm : Moving l w U) (B D k r : ℕ) :
    ∀ᶠ s in l, Portable U s B (depth a D s) k (a s^r) := by
  let C := Observation.capacity B D
  filter_upwards [hw.pos,h,hm C k r,Observation.fit ha D B] with s hp hs hv hf
  have hz : Meet.window a s ≤ Meet.window w s := sub_le_sub_left (Real.log_le_log hp hs) _
  have h₁ := hf.1.trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
  have h₂ : B * (depth a D s:ℝ) ≤ C * Meet.window w s := by
    refine le_trans ?_ h₁
    exact mul_le_mul (Nat.cast_le.mpr (Nat.le_succ _))
      (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  intro i hi x hx S hS v h₀ f h₃
  have he := Real.exp_le_exp.mpr h₂
  exact (truncate (hv i (Observation.time h₁ hi) x hx S
    (hS.trans (Critical.Cut.box_subset (Nat.ceil_mono he))) (-v)
    (by rw [norm_neg]; exact h₀.trans he) f h₃)).trans (pow_le_pow_left₀ hp.le hs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
