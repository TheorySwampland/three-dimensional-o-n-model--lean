module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Status

/-! Use exactly the same recentering map on the two visits and then postprocess the common test. -/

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

theorem centered [Nonempty A] (hc : Consistent U)
    (h : Narrow U s B j k x R ε)
    (hp : Portable U s B j k ε) (hq : Portable U (s+1) B j k ε)
    (hx : ‖x+x'‖ ≤ 1) (hy : ‖x'‖ ≤ 1) (hr : ‖x'‖ ≤ R) :
    Aligned U s (s+1) j k B (x+x') x' (3*ε) := by
  intro i S I _ F hs hn
  obtain ⟨v,hv,n,hn,T,hT,t,G,hG⟩ := hn
  refine (process hc (Toll.project hG)).trans (contract G ?_)
  intro f hf
  have h₀ := hp i hs.1 _ hx T (t.trans hs.2) v hv f hf
  have h₁ := hq i hs.1 _ hy T (t.trans hs.2) v hv f hf
  have h₂ := h i hs.1 _ ((centered_support hT).trans (Critical.Cut.box_subset hn))
    (offset v f) (offset_bound v hf) x' hr
  refine (abs_sub_le _ (WordJet.read k (Profile.test U s i (offset v f) (x+x'))) _).trans ?_
  refine (add_le_add h₀ (abs_sub_le _ (WordJet.read k (Profile.test U (s+1) i
    (offset v f) x')) _)).trans ?_
  rw [abs_sub_comm] at h₁
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
