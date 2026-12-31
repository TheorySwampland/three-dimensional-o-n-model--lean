module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Width
import Mathlib.Tactic.Positivity

/-! The stationary branch is chosen after the large
depth. Only the uniform norm and the lower bound of its
magnetic coordinate enter that choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

variable {A : Type} [Fintype A] {Δ σ : ℝ}

open Recovery.Letter (Word)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Mobius.Table (Clean state stretch)
open Mobius (Inner)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "L" => low Q Δ p


open Letter.Period.Magnetic.Report (Replacement colors)
open Support (Space)
variable {θ : Wide} {β w e : ℕ} {H ε C : ℝ}
    {R : Replacement X.F u Δ σ} {mark : Fin 2 → A → ℝ}

theorem scaling (hβ : X.F.period = width β) (he : 0 < e) (hn : n ≤ e+w) :
    (scale X.F w).val / (width (level X β e):ℝ) * X.F.ratio.val^(e+w-n) =
      (scale X.F n).val := by
  have hp := X.F.ratio.property
  have he' : X.F.ratio.val^e * X.F.ratio.val^w =
      X.F.ratio.val^(e+w-n) * X.F.ratio.val^n := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel hn]
  rw [level_eq X hβ he,Slot.scale_val,Slot.scale_val,div_eq_mul_inv,← mul_inv,
    mul_comm (X.F.ratio.val^w),he',mul_inv_rev,mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero (e+w-n) hp.ne'),mul_one]

def fixed (R : Replacement F u Δ σ) (mark : Fin 2 → A → ℝ)
    (hσ : 0 < σ) (hε : 0 < ε) (hH : 0 < H)
    (Y : A → Mass F u) (hy : ‖Y‖ ≤ H) (ht : ε ≤ |R.scalar mark R.base Y|) :
    Signal A F u Δ σ where
  R := R
  mark := mark
  input _ := Y
  positive := hσ
  amplitude := ⟨ε,hε,.of_forall fun _ => ht⟩
  bounded := by
    refine ⟨‖colors (F := F) (u := u) mark‖ * H+1,by positivity,
      .of_forall fun _ c => ?_⟩
    exact (norm_le_pi_norm _ _).trans (((colors mark).le_opNorm_of_le hy).trans
      (le_add_of_nonneg_right zero_le_one))

theorem stationary (hβ : X.F.period = width β)
    (s : Flow.Spectrum Q Δ) (hg : Supply.Gap σ Q Δ d) (k : ℕ)
    (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)
    (hr : (scale X.F w).val ≤ 1/6) (mark : Fin 2 → A → ℝ)
    (hε : 0 < ε) (hH : 0 < H) :
    let P := X.atWidth θ hθ
    let R := P.replacement hg s k
    ∃ j n, ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ᶠ e in atTop, n < e+w ∧
      ∀ (Y : A → W) (hy : ‖Y‖ ≤ H) (ht : ε ≤ |R.scalar mark R.base Y|),
        Nonempty (Column X (fixed R mark hg.positive hε hH Y hy ht) P.h hw (scale X.F w).val
          (level X β e) j n 0 (e+w-n) C (D e)) := by
  obtain ⟨j,n,hs⟩ := exists_size X.h.fit (scale X.F w).property hr
  let P := X.atWidth θ hθ
  obtain ⟨C,hC,D,hh⟩ := scaled X P.h hw hs w (R := P.replacement hg s k) (P.leg s hg k)
    hβ mark ε H
  refine ⟨j,n,C,hC,D,?_⟩
  filter_upwards [hh] with e he
  exact ⟨he.1,fun Y hy ht => he.2 Y ⟨hg.positive,hε,hH,ht,hy⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
