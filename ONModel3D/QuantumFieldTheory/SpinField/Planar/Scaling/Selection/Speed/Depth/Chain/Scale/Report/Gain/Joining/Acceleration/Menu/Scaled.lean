module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Uniform

/-! A branch initially fitted into one grid cell has an
extra fixed number of scale steps to traverse. Recover the
menu using this corrected depth. -/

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

variable (q : Room X.F u θ (X.F.ratio.val^3)) (hw : η.val ≤ θ.val)
    (hs : Size X.F r j n)

theorem from_input {Y : A → W} (hY : Bounded R mark ε H Y)
    (hf : ∀ a, Fits X.F u r m j n (X.F.ends.inner a))
    {k : ℕ} (h : Prepared X q hw hs m k C (constant X hY) 0) :
    Nonempty (Column X (constant X hY) q hw r m j n 0 k C (probeCost R mark ε j n k * C)) := by
  let s := constant X hY
  let y := s.reading q r m j n 0 k
  obtain ⟨T,ht,hj,he⟩ := h
  let J := (clip (r/2) r).comp (y.graph.comp T)
  let Z : Calibration.Gap.Menu A m (m-m/2) X.m.Q :=
    { J := (lower X.F r (hs.allow X.h) hw).comp J
      probe := fun w => (y.probe w).comp T
      right := he
      inner := fun w v e => by rw [y.inside w v e] }
  refine ⟨hs,hf,J,?_,Z,fun _ => rfl,fun w => ?_,fun f O hx z => ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg (y.graph.comp T))
        (norm_clip (F := X.F) (u := u) (v := r/2) (r := r))).trans hj)
  · have hu : ‖y.probe w‖ ≤ probeCost R mark ε j n k := cost_constant X hY q r m j n k w
    exact ((y.probe w).opNorm_comp_le T).trans (mul_le_mul hu ht (norm_nonneg T)
      ((norm_nonneg (y.probe w)).trans hu))
  exact s.witness q r m j n 0 k f (O.comp (clip (r/2) r)) hx (T z)

include hs in
theorem scaled (w : ℕ)
    (hl : ∀ c, R.leg c R.base = X.F.ends.unit.val^(-Δ) • Slot.point θ (q.centerLeg X.c c))
    (hβ : X.F.period = width β) (mark : Fin 2 → A → ℝ) (ε H : ℝ) :
    ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ᶠ e in atTop, n < e+w ∧
      ∀ (Y : A → W) (hY : Bounded R mark ε H Y),
        Nonempty (Column X (constant X hY) q hw r (level X β e) j n 0 (e+w-n) C (D e)) := by
  have ht := (tendsto_sub_atTop_nat n).comp (tendsto_add_atTop_nat w)
  obtain ⟨C,hC,h⟩ := uniform_input X q hw hs hl (level_limit X hβ) ht mark ε H
  have hf := eventually_all.mpr fun a => hs.fits X.h.lower X.h.upper (level_limit X hβ)
    (X.h.fit.inner a) (X.h.fit.low a)
  refine ⟨C,hC,fun e => probeCost R mark ε j n (e+w-n)*C,?_⟩
  filter_upwards [h,hf,eventually_gt_atTop n] with e he hg hn
  exact ⟨by omega,fun Y hY => from_input X q hw hs hY hg (he Y hY)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
