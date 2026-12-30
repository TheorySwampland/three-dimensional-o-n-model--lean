module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Kernel
public import UniqueCFT.Analysis.Rigidity.Ward.Correct

/-! The same correlations with labels in any finite set, and with one more label in front. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open UniqueCFT.Rigidity.Arc (RealJet inducedGroup inducedSpace)
local instance (N : ℕ) : NormedAddCommGroup (Jet ℂ N) := inducedGroup (Jet ℂ N)
local instance (N : ℕ) : NormedSpace ℝ (Jet ℂ N) := inducedSpace (Jet ℂ N)

open UniqueCFT.Rigidity.Profile (separation Config Vector place extend)
open UniqueCFT.Rigidity (Ward.Kernel Ward.Slots Ward.Joint Ward.RegularKernel Ward.extendSlots Ward.WardLaw
  Ward.Velocity Ward.drive Ward.slot)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated positions neutral kernel)
open scoped ContDiff

section Relabel

variable {ι κ E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V]

/-- Rename the points of a kernel. -/
def relabel (e : κ ≃ ι) (K : Ward.Kernel κ E V) : Ward.Kernel ι E V := fun x c =>
  K (fun j => x (e j.1,j.2)) (c ∘ e)

private def pull (e : κ ≃ ι) : Config ι →L[ℝ] Config κ :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j.1,j.2)

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) {K : Ward.Kernel κ E V}

omit [Fintype ι] [Fintype κ] [NormedSpace ℝ E] [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem update_pull (c : ι → E) (i : ι) (y : E) :
    Function.update c i y ∘ e = Function.update (c ∘ e) (e.symm i) y :=
  Function.update_comp_equiv c e i y

omit [Fintype ι] [Fintype κ] in
theorem relabel_slots {x : Config ι} (h : Ward.Slots K (fun j => x (e j.1,j.2))) :
    Ward.Slots (relabel e K) x where
  add c i y z := by simp only [relabel,update_pull]; exact h.add _ _ y z
  smul c i t y := by simp only [relabel,update_pull]; exact h.smul _ _ t y

theorem relabel_region [Nontrivial ι] [Nontrivial κ] {x : Config ι}
    (hx : x ∈ (separation ι).region) : (fun j => x (e j.1,j.2) : Config κ) ∈ (separation κ).region := by
  rw [region_injective] at hx ⊢
  exact hx.comp e.injective

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem relabel_smooth [Nontrivial ι] [Nontrivial κ]
    (h : ∀ c, ContDiffOn ℝ 1 (fun y => K y c) (separation κ).region) (c : ι → E) :
    ContDiffOn ℝ 1 (fun y => relabel e K y c) (separation ι).region :=
  (h (c ∘ e)).comp (pull e).contDiff.contDiffOn fun _ hx => relabel_region e hx

theorem relabel_ward [Nontrivial ι] [Nontrivial κ] {D : E →L[ℝ] E} (h : Ward.WardLaw D K) :
    Ward.WardLaw D (relabel e K) := by
  intro x hx Y c
  have h₁ := h _ (relabel_region e hx) Y (c ∘ e)
  refine h₁.congr_deriv ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  have h₂ : Ward.slot D (c ∘ e) j = Ward.slot D c (e j) ∘ e := by
    rw [Ward.slot,Ward.slot,update_pull,Equiv.symm_apply_apply]
    rfl
  rw [h₂]
  rfl

end Relabel

variable {N q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N)

/-- One more neutral label at the free point of an insertion. -/
def moreKernel (q : ℕ) : Ward.Kernel (Option (Fin q)) (Fin r → Jet ℂ N) (Jet ℂ N) :=
  relabel (finSuccEquiv q) (arcKernel a M p w φ (q+1))

theorem more_extend (x : Region q) (y : Vector) (c : Fin q → Fin r → Jet ℂ N) (u : Fin r → Jet ℂ N) :
    moreKernel a M p w φ q (extend x y) (Ward.extendSlots c u) =
      arcKernel a M p w φ (q+1) (front y x) (Fin.cons u c) := by
  have h₁ : (fun j : Fin (q+1) × Fin 3 => extend x y (finSuccEquiv q j.1,j.2)) = front y x := by
    funext j
    obtain ⟨i,k⟩ := j
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · simp only [finSuccEquiv_succ]
      rfl
  have h₂ : Ward.extendSlots c u ∘ finSuccEquiv q = Fin.cons u c := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    simp only [Function.comp_apply,finSuccEquiv_succ,Fin.cons_succ]
    rfl
  rw [moreKernel,relabel,h₁,h₂]

theorem more_slots (x : Config (Option (Fin q))) : Ward.Slots (moreKernel a M p w φ q) x :=
  relabel_slots _ (arc_slots a M p w φ _)

theorem more_regular (h : Available s) [Nontrivial (Fin q)] : Ward.RegularKernel (moreKernel a M p w φ q) := by
  have : Nontrivial (Fin (q+1)) := (finSuccEquiv q).nontrivial
  refine relabel_smooth _ fun c => ?_
  rw [region_separated]
  exact (arc_smooth a M p w φ h c).of_le (by exact_mod_cast le_top)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
