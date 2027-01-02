module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Use
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Neighbor

/-! One cutoff and one eventual sample tail work simultaneously for every auxiliary path and every admissible direction. -/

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
open Filter Asymptotics Real Meet
open Magnetic.Word.Observation (order)
open scoped Topology

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ℕ} {w a A₀ : ℕ → ℝ} {N₀ : ℕ → ℕ}
    {u : ℕ → X} {R : ℝ} {D r : ℕ} {z : ℕ → ℤ → Letters A}

set_option maxHeartbeats 2000000 in
theorem all_paths (hw : PositiveScale l w) (hr : Depth.Reserve l w)
    (hmov : Moving l w U) (hn : (fun s => w (s+1)) =O[l] w) (hd : u =O[l] w)
    (hu : Trace.Source l N₀ K z U) (hT : Weight.Room l w A₀ N₀)
    (hc : Cylinders l w u U) (hR : 0 < R) (hD : 1 ≤ D) (hB : 1 ≤ B) (r : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ s in l,
      let j := depth (rootScale w) D s
      ∀ n ≤ j^B, ∀ (i : ℤ) {S : Finset Site} {I : Type} [Fintype I]
      (F : Kernel (↥S → A) I), Trace.Path K B j n i F →
      ∀ x, ‖x‖ ≤ R*w s → distance U s (s+1) i (u s+x) x k F ≤ 6*rootScale w s^r := by
  let d := order r
  have ha := root_pos hw
  filter_upwards [aligned hw hr hn hmov hu.consistent hc hR B D (2*(r+3)),
    eventually_ge_atTop d] with k hk hd'
  have hl := ha.zero.const_mul (k+1:ℝ)
  rw [mul_zero] at hl
  filter_upwards [neighbor hw hr hn hT hu hD hB k d d,hk,root_direction hw hd R,
    ha.pos,ha.zero.eventually_le_const (by norm_num : (0:ℝ)<1/50),
    hl.eventually_le_const (by norm_num : (0:ℝ)<1/4),
    Observation.length ha hD B,Observation.cheap ha hD d]
    with s hv hs he hp hα hh hlen hcheap j n hnj i S I _ F hf x hx
  obtain ⟨h₀,h₁⟩ := he x hx
  have h₂ : rootScale w s ≤ 1 := by linarith only [hα]
  exact use_path hu.consistent hf h₀ h₁ hnj hp hα hh (hlen n hnj) hd' hcheap
    hv.1 hv.2 (hs x hx (h₀.trans h₂) (h₁.trans h₂))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
