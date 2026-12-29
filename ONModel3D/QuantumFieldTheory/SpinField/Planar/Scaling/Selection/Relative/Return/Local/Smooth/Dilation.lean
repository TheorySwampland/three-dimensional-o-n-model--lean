module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid

/-! The physical kernel inherits smoothness from its scalar grid
limits. A unit dilation advances each label by its actual transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Filter
open scoped Classical Matrix Topology ContDiff

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
  {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "b" => (width m:ℝ)

def Label.advance (w : Label s) : Label s :=
  {w with vector := (C (b^(-w.energy)) : R) • w.frame.unipotent.mulVec w.vector}

theorem Label.advance_input (w : Label s) (n : ℕ) :
    w.advance.input (n+1) = w.input n := by
  have hb : 0 < b := zero_lt_two.trans v.wide
  have he : b^(w.energy) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  change w.frame.normalized (n+1) ((C (b^(-w.energy)) : R) • w.frame.unipotent.mulVec w.vector) =
    w.frame.normalized n w.vector
  simp only [Band.Frame.normalized]
  rw [Matrix.mulVec_smul,map_smul,smul_smul,Matrix.mulVec_mulVec,pow_succ w.frame.correction,
    Matrix.mul_assoc,w.frame.correction_mul,Matrix.mul_one,← map_mul,pow_succ (b^w.energy),
    Real.rpow_neg hb.le,mul_assoc,mul_inv_cancel₀ he,mul_one]

private theorem snap_dilation (n : ℕ) (x : Region q) :
    Grid.snap (width m) n (b • x) = Grid.snap (width m) (n+1) x := by
  funext i
  simp only [Grid.snap,Pi.smul_apply,smul_eq_mul,pow_succ,mul_assoc]

private theorem dilation_separated {x : Region q} (hx : x ∈ separated q) :
    b • x ∈ separated q := by
  intro i j h
  apply hx
  funext k
  have he := congrFun h k
  change b*x (i,k) = b*x (j,k) at he
  exact mul_left_cancel₀ (Nat.cast_pos.mpr (width_pos m) : (0:ℝ) < b).ne' he

private theorem radix_one_lt (v : Model Q Δ m A) : 1 < width m := by
  exact_mod_cast ((by norm_num : (1:ℝ) < 2).trans v.wide)

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
  (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M

theorem kernel_smooth (h : Available s) (P : Fin q → Label s) (L : Dual ℝ B) :
    ContDiffOn ℝ ∞ (fun x => L (kernel a M P x)) (separated q) :=
  (Grid.limit_contDiffOn (radix_one_lt v) open_separated (h.estimates a M P L) []).congr
    fun _ hx => kernel_read a M h P L hx

theorem kernel_rapid (h : Available s) (P : Fin q → Label s) (L : Dual ℝ B)
    {K : Set (Region q)} (hK : IsCompact K) (hKU : K ⊆ separated q) {D : ℝ} (hD : 0 < D) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ z, Grid.point (width m) n z ∈ K →
      |L (kernel a M P (Grid.point (width m) n z))-gridRead a M L P n z| ≤ C*(Grid.mesh (width m) n)^D := by
  obtain ⟨C,hC,hr⟩ := Grid.limit_grid_error_real
    (radix_one_lt v) open_separated (h.estimates a M P L) hK hKU hD
  refine ⟨C,hC,hr.mono fun n hn z hz => ?_⟩
  rw [kernel_read a M h P L (hKU hz)]
  simpa only [Real.norm_eq_abs] using hn z hz

theorem kernel_dilation (h : Available s) (P : Fin q → Label s)
    {x : Region q} (hx : x ∈ separated q) :
    kernel a M P (b • x) = kernel a M (fun i => (P i).advance) x := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  have hleft := kernel_tendsto a M h P L (dilation_separated (m := m) hx)
  have hright := (kernel_tendsto a M h (fun i => (P i).advance) L hx).comp (tendsto_add_atTop_nat 1)
  have he (n : ℕ) : batch (fun i => (P i).advance) (n+1) = batch P n :=
    funext fun i => (P i).advance_input n
  exact tendsto_nhds_unique hleft (hright.congr fun n => by
    simp only [Function.comp_apply,snap_dilation,gridRead,he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
