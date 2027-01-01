module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Installed

/-! The installed private rules preserve the same strict interior
support under every finite calibration and every private averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter.Physical (daughter below below_self below_closed indexDecidable stopDecidable)
open Frontier.Letter.Physical.TreeLaw (live first_live child_live nodeDecidable)
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m r j l : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {i u : ↥L.nodes} {d : ↥(box m)}

open UniqueCFT.Report (Law)
open Frontier.Letter.Physical.TreeLaw (Rules chain stops)
open Frontier (Ordered)
open Carrier.Spin (Central)
variable {B : Type} [Fintype B] (q : Law B) (K : Rules B m)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (g : (↥A → B) → ℝ)
    {S : Finset ↥L.nodes}

theorem active_closed (h : ∀ j, Central m r (K j)) :
    (chain q K L).Closed (activeNodes A r) := by
  rintro _ ⟨⟨_|i,v⟩,hv⟩ hi x y he
  · rfl
  exact h i v _ _ fun d hd => he ⟨(i,L.down i v d),L.closed i v hv d⟩
    (active_iff.mpr (.next (active_iff.mp hi) hd rfl))

theorem local_eval (h : ∀ j, Central m r (K j)) (S : Finset ↥L.nodes)
    {f : (↥L.nodes → B) → ℝ} (hf : Ordered.Uses (activeNodes A r) f) :
    Ordered.Uses (activeNodes A r) (fun w => (chain q K L).eval () w S f) := by
  intro x y he
  dsimp only
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · rw [Ordered.eval_empty,Ordered.eval_empty]
      exact hf _ _ he
    obtain ⟨i,hi,ht⟩ := exists_max_image S (chain q K L).level hs
    rw [Ordered.remove _ _ _ hi ht,Ordered.remove _ _ y hi ht]
    exact ih _ (erase_ssubset hi) ((active_closed q K h).refresh hf () i)

omit [Fintype B] in
theorem uses_targets : Ordered.Uses (activeNodes A r) (g ∘ stops A ha) := by
  intro x y he
  refine congrArg g (funext fun i => he _ (active_iff.mpr (.first ?_)))
  rw [← (ha i.val i.property).choose_spec]
  exact i.property

open Reference Experiment
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)

theorem installed {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} {Y : Channel (width m) B} {β : Group3 →* Equiv.Perm B}
    {hc : Meet.Mixing.Interior Y} {F H α : ℝ}
    {R : Calibration.Adjustment B E m r} {a : Capacity hc F α H} {p : Law B}
    {l : Filter ι} (e : Installed a R p β M l) (i : ι) (j : ℕ) :
    Central m r (e.rules i j) := by
  intro z w v he
  ext b
  change (rule hc 0 w).mass b + R.change p (e.finite i j z) w b =
    (rule hc 0 v).mass b + R.change p (e.finite i j z) v b
  rw [e.support 0 w v he,R.change_inner p _ w v he b]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
