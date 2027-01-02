module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Price

/-! Transfer neighboring real expansions on all sparse multiscale observations. The order is chosen before all supported kernels and test directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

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


set_option maxHeartbeats 1800000 in
theorem sparse (hw : PositiveScale l w) (hr : Depth.Reserve l w)
    (hmov : Moving l w U) (hn : (fun s => w (s+1)) =O[l] w) (hd : u =O[l] w)
    (hu : Trace.Source l N₀ K z U) (hT : Weight.Room l w A₀ N₀)
    (hc : Meet.Mixing.Interior K) (hm : 1 ≤ m)
    (h : Cylinders l w u U) : Sparse l w u K U := by
  intro B q M R hR
  let D := Transfer.horizon B
  obtain ⟨C,hC,ha⟩ := Transfer.cover hm hc q
  have hD : 1 ≤ D := Transfer.horizon_pos _
  have hh := Transfer.root_pos hw
  have hj := Observation.top hh hD
  filter_upwards [Transfer.all_paths hw hr hmov hn hd hu hT h hR hD hC (2*M+1)] with k hk
  filter_upwards [hk,hj.eventually ha,Transfer.scope hw B,Transfer.root_eq hw,hw.pos,
    hh.zero.eventually_le_const (by norm_num : (0:ℝ)<1/6)]
    with s hs h₀ h₁ h₂ hp h₃ i hi S hS I _ F n hn' hf g hg x hx
  obtain ⟨t,ht,P,hP,hpath⟩ := Transfer.coverage h₀ h₁ hi hS F hn' hf
  rw [← hP]
  refine (Transfer.evaluate_le (U := U) (s := s) (s' := s+1) (i := i)
    (x := u s+x) (x' := x) (k := k) P hg).trans ((hs t ht i P hpath x hx).trans ?_)
  rw [pow_succ',← mul_assoc,pow_mul,h₂]
  exact mul_le_of_le_one_left (pow_nonneg hp.le _) (by linarith only [h₃])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
