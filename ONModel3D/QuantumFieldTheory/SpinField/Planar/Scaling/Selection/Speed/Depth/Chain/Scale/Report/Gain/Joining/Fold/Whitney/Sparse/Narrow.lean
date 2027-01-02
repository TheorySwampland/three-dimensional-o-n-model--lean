module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Portable

/-! For a fixed path budget, a centered polynomial neighborhood is covered by the original small-box hypothesis. -/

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

def Narrow (U : ℤ → Reference.Expansion ℕ A X) (s B j k : ℕ)
    (d : X) (R ε : ℝ) :=
  ∀ i : ℤ, i.natAbs ≤ B*j →
    ∀ S ⊆ box (j^B), ∀ f : (↥S → A) → ℝ, (∀ y, |f y| ≤ 1) →
    ∀ x, ‖x‖ ≤ R →
      |WordJet.read k (Profile.test U s i f (d+x)) -
       WordJet.read k (Profile.test U (s+1) i f x)| ≤ ε

theorem narrow (hw : PositiveScale l w) (ha : PositiveScale l a)
    (h : ∀ᶠ s in l, w s ≤ a s) (hc : Cylinders l w u U)
    (hR : 0 < R) (B D r : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ s in l, Narrow U s B (depth a D s) k (u s) (R*w s) (a s^r) := by
  let C := Observation.capacity B D
  have hC : 1 ≤ C := by unfold C Observation.capacity; nlinarith
  filter_upwards [hc C C r R hR] with k hk
  filter_upwards [hw.pos,h,ha.large,hk,Observation.fit ha D B,Observation.lower hw hC]
    with s hp hs hh hv hf hd i hi S hS f h₀ x hx
  have hz : Meet.window a s ≤ Meet.window w s := sub_le_sub_left (Real.log_le_log hp hs) _
  have h₁ := hf.1.trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
  have h₂ : depth a D s ^ B ≤ depth w C s ^ C := by
    exact_mod_cast hf.2.trans (pow_le_pow_left₀ (zero_le_one.trans hh) (hz.trans hd) C)
  exact (hv i (Observation.time h₁ hi) S (hS.trans (Critical.Cut.box_subset h₂))
    f h₀ x hx).trans (pow_le_pow_left₀ hp.le hs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
