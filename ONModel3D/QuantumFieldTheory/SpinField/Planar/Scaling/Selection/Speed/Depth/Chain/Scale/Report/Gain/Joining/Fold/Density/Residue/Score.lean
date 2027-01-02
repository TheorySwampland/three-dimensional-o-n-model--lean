module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ratio of the two actual distances is bounded. After dividing by the physical reference, the wall estimate gives a fixed bound on every score in the observed panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Critical Reference Filter Finset Real MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open Mesh.Root.Block (width width_pos center)
open Survey (Index span thickness shell referenceMass surface centerMark)
open Contact (Parcel)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Equator.Window.Ramp.Budget.Trial.Relay (turn FirstRate)
open Chain.Scale.Report.Gain (Trace.half Trace.flips_covariant)
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j L n : ℕ} {ν : State}
    {P : Sensor (A × Tag.Bits) 0 L} {K : Channel (width m) (A × Tag.Bits)}
    {β : Group3 →* Equiv.Perm A} {w : List Signal.Mark}
    {α C W M ζ : ℝ}
local notation "Ω" => SpinConfiguration 2
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
variable [MeasurableSpace A] [MeasurableSingletonClass A]
open Meet.Mixing (mean)
open Meet.Calibration (normalized)
open Survey (panel observedAt outcome)
local notation "R₀" => referenceMass (K := K) (g := g) (H := H₀) Tag.mark w (Reference.Sensor.draw (reader P) ν)
local notation "marker" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

def rangePrice (m g : ℕ) := ((8 * width m * g * 2 : ℕ) : ℝ)

def amount (m g : ℕ) (W C M : ℝ) := 2*(W*(C*rangePrice m g)*M)

set_option maxHeartbeats 1300000 in
theorem normalized_bound (ha : Growth ν α C) (hP : Covariant (bits β) (reader P))
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hM : 1 ≤ M)
    (hr : ∀ n ≥ L, FirstRate ν 0 L n W)
    (hm : 1 < width m) (hg : 8 ≤ g) (hh : 4 ≤ H₀)
    (hp : Parcel m g 0 j K w) (i : Index w)
    (he : leg ν ((w.get i).2.1 * width L) ≤ M*√(R₀ i)*leg ν L) :
    0 < R₀ i ∧ ∀ σ, |(√(R₀ i))⁻¹ * surface P Tag.mark m g H₀ (w.get i) σ| ≤ amount m g W C M := by
  let d := (w.get i).2.1 * width L
  let n := span m g H₀ (w.get i) L
  have hν := ha.free
  have hℓ := leg_pos hν L
  have h₀ := zero_le_one.trans hM
  have h₁ := zero_le_one.trans hW
  have hC := ha.constant_pos
  have hp₀ := pos_of_mul_pos_right (pos_of_mul_pos_left
    ((leg_pos hν d).trans_le he) hℓ.le) h₀
  refine ⟨Real.sqrt_pos.mp hp₀,?_⟩
  obtain ⟨hd,hu,hsize,_⟩ := Magnet.span_size hm hg hh hp i L
  change 16*n ≤ d at hd
  change d ≤ 8*width m*g*n at hu
  have hE : 0 < Survey.extentBox m j := by unfold Survey.extentBox; have := width_pos m; positivity
  have hs : 2*width L ≤ n := (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right 2 (Nat.sqrt_pos.mpr (Nat.mul_pos (by decide : 0 < 6) hE)))).trans hsize
  have hℕ : L ≤ n-1 := by unfold width at hs; omega
  have hdn : (d:ℝ) ≤ rangePrice m g*(n-1:ℕ) := by
    unfold rangePrice
    exact_mod_cast hu.trans (by rw [mul_assoc (8*width m*g) 2 (n-1)]; exact Nat.mul_le_mul_left _ (by omega))
  have hnear := Expense.compare ha (hL.trans hℕ) (by omega : n-1 ≤ d) hdn
  have hfull := hnear.trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg hC.le (Nat.cast_nonneg _)))
  intro σ
  unfold surface
  rw [Function.comp_apply,abs_mul,abs_of_pos (inv_pos.mpr hp₀),inv_mul_le_iff₀ hp₀]
  refine (on_wall hν hP hℕ (hr _ hℕ) h₁ _ _).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hℓ]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfull h₁)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold amount
  ring

set_option maxHeartbeats 1600000 in
theorem score (ha : Growth ν α C) (hP : Covariant (bits β) (reader P))
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hM : 1 ≤ M)
    (hr : ∀ n ≥ L, FirstRate ν 0 L n W)
    (hm : 1 < width m) (hg : 8 ≤ g) (hh : 4 ≤ H₀)
    (hp : Parcel m g 0 j K w) (hc : Meet.Mixing.Interior K)
    (hv : Recovery.Letter.Restart.Repeated L P.read) (hz : 0 < ζ)
    (he : ∀ i : Index w, leg ν ((w.get i).2.1 * width L) ≤ M*√(R₀ i)*leg ν L) :
    let T := panel K Y₀ marker w
    let q := mean ((reader P).draw ν) T.sites
    ∀ a ∈ T.atoms, ∀ i ∈ T.legs, |T.score q a i| ≤ amount m g W C M+1 := by
  intro T q a ha' i _
  let μ := outcome K Y₀ w (reader P) ν
  let F := fun i : Index w => surface P Tag.mark m g H₀ (w.get i)
  have hf : ∀ i, Test (F i) 1 := fun i =>
    Survey.surface_test P Tag.mark (fun i x => (Tag.abs_mark i x).le) m g H₀ (w.get i)
  have hf₀ := Survey.surface_fibers (g := g) (H := H₀) P Tag.mark (fun i x => (Tag.abs_mark i x).le)
    w ha.free hc hv hz
  have h₁ := fun i => normalized_bound ha hP hL hW hM hr hm hg hh hp i (he i)
  have hpos := hf₀.positive (fun i => (h₁ i).1)
  have htail := TreeJet.Overflow.panel_bound hf₀ (fun i => (h₁ i).1) i (Survey.original_key Y₀ w (i := i))
    ((hf i).comp measurable_fst |>.integrable μ)
    (Z := normalized R₀ (fun i y => F i y.1) i)
    (Filter.Eventually.of_forall fun y => (h₁ i).2 y.1)
    (E := 0) (by rw [sub_self]; simp [Meet.Marker.Second])
  by_contra! hb
  have hle := (single_le_sum (f := fun x => q (T.joint x) *
    (if amount m g W C M + 1 < |T.score q x i| then 1 else 0))
    (fun x hx => mul_nonneg (hpos.joint x hx).le (by split <;> norm_num)) ha').trans htail
  rw [ite_eq_left hb,mul_one,zero_pow (by decide : 2 ≠ 0)] at hle
  exact (hpos.joint a ha').not_ge hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
