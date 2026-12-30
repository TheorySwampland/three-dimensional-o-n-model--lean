module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Regular
import Mathlib.Tactic.Linarith

/-! Prepending a new stress slot gives the extra entry of the tensor.
The identity for ordered configurations is independent of whether the enlarged
list satisfies the packing condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured axialUnit)
open Planar.Stress.Fixed (Observable)
open Planar.Stress (position)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R A K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Thermal.Exclusion.Delete.Exterior hiding position
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready)
open Planar.Stress.Multiple.Expansion.Window (Block)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)

variable {u : Slots} {B M κ δ ρ t e : ℝ} {b : Block}
    {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table}

open Thermal.Exclusion.Delete.Exterior.Shell (Entry region)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (chart)
open Planar.Stress (Tensor)

variable {ι : Type} [Fintype ι] {D : Planar.Stress.Multiple.Expansion.Window.Table ι}
    {y : Point 2}

open Thermal.Exclusion.Delete.Exterior.Shell.Flow (agreement inner_fixed)

private theorem append_first {α : Type} {l n : ℕ}
    (x : α) (f : Fin (l+1) → α) (g : Fin l → α) (h : Fin n → α)
    (hf : f 0 = x) (hg : ∀ i, f i.succ = g i) (i : Fin (l+1+n)) :
    Fin.append f h i =
      Fin.cons (α := fun _ => α) x (Fin.append g h) (Fin.cast (Nat.succ_add l n) i) := by
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    cases i using Fin.cases with
    | zero => exact hf
    | succ i =>
      change f i.succ = Fin.append g h (Fin.castAdd n i)
      rw [hg, Fin.append_left]
  | right i =>
    rw [Fin.append_right]
    have he : Fin.cast (Nat.succ_add l n) (Fin.natAdd (l+1) i) =
        (Fin.natAdd l i).succ := by
      ext
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ, Nat.succ_add]
    rw [he, Fin.cons_succ, Fin.append_right]

private theorem same_mean {l k : ℕ} (h : l = k) {f : Fin l → Mark} {g : Fin k → Mark}
    {v : Config 2 l} {w : Config 2 k}
    (hf : ∀ i, f i = g (Fin.cast h i)) (hv : ∀ i, v i = w (Fin.cast h i)) :
    mean Λ Δ W f v = mean Λ Δ W g w := by
  subst k
  have h₁ : f = g := funext hf
  have h₂ : v = w := funext hv
  rw [h₁,h₂]

theorem mean_cons (y : Point 2) (a : Entry) (x : Config 2 b.n) :
    mean Λ Δ W (marks ((y,a)::u) b) (config R ((y,a)::u) ρ t x) =
      tensorAt Λ Δ W (marks u b) (config R u ρ t x) (R • chart ρ t y) a.1 a.2 := by
  rw [tensorAt_apply]
  refine same_mean (Nat.succ_add u.length b.n) ?_ ?_
  · exact append_first (α := Mark) (.inr (a.1,a.2)) (fun i => .inr (((y,a)::u).get i).2)
      (fun i => .inr (u.get i).2) (fun j => .inl (b.l j)) rfl (fun _ => rfl)
  · exact append_first (R • chart ρ t y) (centre R ((y,a)::u) ρ t) (centre R u ρ t)
      x rfl (fun _ => rfl)

theorem chart_free (hR : 0 < R) (hr : Ready ρ t) (hu : Valid u)
    (hy : y ∈ region (Point 2)) (hn : y ∉ Packing.sites u)
    {x : Config 2 n} (hx : Free₀ (128*R) x) :
    Free₀ R (Fin.cons (R • chart ρ t y) (config R u ρ t x)) := by
  have hd := hr.close.distortion y 0
  rw [inner_fixed (x := 0) (by simp), (agreement hy ρ t).self_of_nhds,
    dist_zero_right, dist_zero_right] at hd
  have hb : 48*R < ‖R • chart ρ t y‖ ∧ ‖R • chart ρ t y‖ < 85*R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm 48, mul_comm 85]
    exact ⟨mul_lt_mul_of_pos_left (by linarith only [hy.1,hd.1]) hR,
      mul_lt_mul_of_pos_left (by linarith only [hy.2,hd.2]) hR⟩
  have h := config_free hR hr hu hx
  refine ⟨Fin.cons_injective_iff.mpr ⟨?_,h.1⟩,?_⟩
  · rintro ⟨k,hk⟩
    cases k using Fin.addCases with
    | left i =>
      rw [config, Fin.append_left, centre] at hk
      have he := hr.injective (hu.2 _ (point_mem u i)) hy (smul_right_injective (Point 2) hR.ne' hk)
      exact hn (he ▸ point_mem u i)
    | right i =>
      rw [config, Fin.append_right] at hk
      have hi : 10*(128*R) < ‖x i‖ := hx.2 i
      linarith only [hR,hb.2,hi,congrArg norm hk]
  · intro i
    cases i using Fin.cases with
    | zero =>
      show 10*R < ‖R • chart ρ t y‖
      linarith only [hb.1,hR]
    | succ i => exact h.2 i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
