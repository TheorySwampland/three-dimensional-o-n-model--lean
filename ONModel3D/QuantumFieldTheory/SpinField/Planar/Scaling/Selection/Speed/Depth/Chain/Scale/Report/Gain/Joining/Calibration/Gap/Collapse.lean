module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.External
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Cascade

/-! A collection of exterior tests is shared by all roots and modes.
Each ordered sequence of edits can be represented by a single pass
before collecting the Fourier expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset Network Network.Flow
open Network.Flow.Slot (Mass)
open Recovery.Letter (Word)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (Active Mode Step site site_mem site_inj mesh_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {Ω : Type*}

structure Exterior (Ω : Type*) (A E : Type) [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) where
  base : Ω → Word A m → ℝ
  source : Ω → Children A E m
  variation : Ω → Grid m → Word A m → ℝ
  test : Ω → E →L[ℝ] ℝ
  centered : ∀ ω i w, ∑ a, variation ω i (Function.update w i a) = 0

def collapse (P : Pass A E m r) (v : (A → E) →L[ℝ] E) : Sweep A E m r :=
  ⟨1,v,fun _ => P⟩

theorem collapse_output (P : Pass A E m r) (v : (A → E) →L[ℝ] E) (x : A → E) :
    (collapse P v).output x = P.advance (v x) := rfl

theorem collapse_edit (P : Pass A E m r) (v : (A → E) →L[ℝ] E) (x : A → E) (w : Word A m) :
    (collapse P v).edit w x = P.edit w (v x) := by
  change Pass.change (fun _ => P) 1 w (v x) = _
  rw [Pass.change,sum_range_one,Pass.run]
  rfl

variable {κ Θ : Type} [Fintype Θ] {F : Frame κ} {u Δ σ d L : ℝ}
    (S : Step F u Δ σ m A Θ) (U : A → Mass F u) (X : Exterior Ω A (Mass F u) m)

local notation "G" => Mass F u
local notation "Sites" => Active m S.r

structure Finished (s : Sites) (j : Fin s.val.card → Mode A) (k : Fin s.val.card)
    (r : ℕ) (L d : ℝ) where
  pass : Pass A G m r
  price : ∀ x, ‖pass.advance x‖ ≤ L^s.val.card * (width m:ℝ)^(-d) *
    (‖x‖ * ∏ l ∈ univ.erase k, leg S s j l U)
  observe : ∀ ω, let x := input S.mark (j k) (X.source ω (site s.val k))
    (∑ w, X.variation ω (site s.val k) w * symbol S.mark s.val j w) +
      ∑ w, X.base ω w * pass.edit w x = X.test ω (pass.advance x)

theorem finish (s : Sites) (j : Fin s.val.card → Mode A) (k : Fin s.val.card)
    {N M : ℕ} (f : Fin s.val.card → ℕ) (Z : Tests Ω A G m)
    (W : ℕ → ℝ) (hw : W 0 = 1) (ht : W N = (width m:ℝ)^d)
    (h : Cascade Z r W L (univ.erase k) f (fun l => leg S s j l U) M N)
    (hz : ∀ ω, Z.row ω = X.base ω) (hl : ∀ ω, Z.read ω N = X.test ω)
    (hi : ∀ ω, Z.read ω 0 (input S.mark (j k) (X.source ω (site s.val k))) =
      ∑ w, X.variation ω (site s.val k) w * symbol S.mark s.val j w) :
    Nonempty (Finished S U X s j k r (L^3) d) := by
  obtain ⟨P,hp,hc⟩ := h.total
  refine ⟨P,fun x => ?_,fun ω => ?_⟩
  · have hb := mesh_pos m
    have hx := hc x
    rw [hw,one_mul,ht,card_erase_add_one (mem_univ _)] at hx
    rw [card_univ,Fintype.card_fin] at hx
    rw [Real.rpow_neg hb.le]
    exact ((le_inv_mul_iff₀ (Real.rpow_pos_of_pos hb _)).mpr hx).trans_eq (by ring)
  · dsimp only
    rw [← hi,← hz,← hl]
    exact hp ω _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
