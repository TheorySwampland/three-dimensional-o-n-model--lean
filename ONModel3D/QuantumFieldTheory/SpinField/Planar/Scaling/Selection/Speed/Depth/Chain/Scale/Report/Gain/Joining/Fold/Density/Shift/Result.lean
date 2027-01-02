module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Read

/-! Transport the spatial constant of the centered projection unchanged. One power series works for all translations and all allowed observation radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift

open Filter Finset Reference MeasureTheory NonGaussian
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair extract)
open Actual.Update.Ring (Step)
open Actual.Jet (point layers following Tame input Fields Laws Solvers Panel curve)
open Actual.Reverse (normAt)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (display crop table_crop)
open Meet.Reading (positive)
open Fold.Potential.Posterior (Envelope)
open Fold.Potential.Center (corrected)
open Fold.Potential (signal Column Screen)
open Word.Arm (Sampling)
open WordJet (Direction)
open Real (exp)
open PowerSeries (coeff)
open Asymptotics
open scoped Classical Topology

local notation "τ" => StatisticalMechanics.move

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {N m n k a : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {L : ℕ → ℝ}
variable [NormedSpace ℝ X] {D : Detector A X} {hN : D.sites ⊆ box N}
    {u : ∀ n, Sampling X (n+1)}
    (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (he : Screen ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (hν : IsFreeBoundaryState betaChi ν)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) (display hν).choose)
    (hL : Tendsto L l atTop) (hR : L =o[l] fun s => (R s:ℝ))
open Fold.Potential.Cell (block value predicted predicted_coeff)
local notation "V₀" => Fold.Potential.Center.corrected hκ hq F V
local notation "p₀" => (fun s i => positive (hq s i) hκ)
local notation "U₀" => (fun s (x : X) i => point hκ (hq s) (Y s x) (F s x) i)
local notation "Z₀" => (fun s (x : X) i => point hκ (hq s) (V₀ s x) (T s x) i)

open Actual.Update.Ring (moment_iff)
open Fold.Potential.Posterior.Paid (norm_add)

omit [Nonempty A] in
theorem chain {p : Letters A} (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)
    {M r : ℕ} (hr : 0 < r) {v : Site} (hg : τ v (box M) ⊆ box N)
    {f : Word A N → Direction} {g j : Word A M → Direction} {ε : ℝ}
    (hf : Fold.Potential.Posterior.Envelope p k r ε (f - g ∘ crop hg))
    (hj : Fold.Potential.Posterior.Envelope p k r ε (fun x => g x - j x)) :
    Fold.Potential.Posterior.Envelope p k r (2*ε) (f - j ∘ crop hg) := by
  intro i hi
  have hw := (table_crop hp hh hg).moment (k := r) (M := ε) (fun x => coeff i (g x - j x))
  have hb := (moment_iff hp hr _).mp (hw.mpr ((moment_iff hp hr _).mpr (hj i hi)))
  have he : (fun x => coeff i ((f - j ∘ crop hg) x)) =
      (fun x => coeff i ((f - g ∘ crop hg) x)) +
      ((fun x => coeff i (g x - j x)) ∘ crop hg) := by
    funext x
    simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,map_sub,sub_add_sub_cancel]
  rw [he,two_mul]
  exact (norm_add p hr _ _).trans (add_le_add (hf i hi) hb)

include b h he ht ht' hL hR

theorem uniform (B E : ℝ) (k r : ℕ) (hr : 2 ≤ r) (a : ℕ) (ha : 8 ≤ a) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i : ℕ, (((i:ℤ)-R s).natAbs:ℝ) ≤ B*L s →
      ∃ c : Direction, ∀ M : ℕ, L s^2 ≤ M → ∀ v ∈ box M,
        ∀ hf : τ (width m • v) (box (combine M m)) ⊆ box (combine (a*M) m),
        ∀ hg : τ v (box M) ⊆ box (a*M),
        Fold.Potential.Posterior.Envelope (q s (i+1)) k r (exp (-(E*L s)))
          (Backward.kernel hc (p₀ s i) (U₀ s x i) (a*M) (Fold.Potential.Cell.block hκ hq V₀ s x i m M ∘ crop hf) -
            (fun z => Fold.Potential.Cell.value hκ hq V₀ s x (i+1) M (crop hg z) + c)) := by
  have hr' : 0 < r := by omega
  filter_upwards [hL.eventually_ge_atTop 2,
    Fold.Potential.Cell.projected b h he ht hL hR B (E+1) k r hr,
    read b h hν ht' hL hR B (E+1) k r hr' a ha]
    with s h₂ h₀ h₁ x hx i hi
  obtain ⟨c,hc⟩ := h₀ x hx i hi
  refine ⟨c,fun M hM v hv hf hg => ?_⟩
  have hh' := chain (p₀ s (i+1)) (hh s (i+1)) hr' hg
    (j := fun z => Fold.Potential.Cell.value hκ hq V₀ s x (i+1) M z + c)
    (h₁ x hx i hi M hM v hv hf hg)
    ((hc M hM).mono le_rfl (by omega) le_rfl)
  exact hh'.mono le_rfl le_rfl (absorb h₂)

theorem result (B E : ℝ) (k r : ℕ) (hr : 2 ≤ r) (a : ℕ) (ha : 8 ≤ a) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i : ℕ, (((i:ℤ)-R s).natAbs:ℝ) ≤ B*L s →
      ∀ M : ℕ, L s^2 ≤ M → (M:ℝ) ≤ exp (B*L s) → ∀ v ∈ box M,
        ∀ hf : τ (width m • v) (box (combine M m)) ⊆ box (combine (a*M) m),
        ∀ hg : τ v (box M) ⊆ box (a*M), ∃ c : Direction,
        Fold.Potential.Posterior.Envelope (q s (i+1)) k r (exp (-(E*L s)))
          (Backward.kernel hc (p₀ s i) (U₀ s x i) (a*M) (Fold.Potential.Cell.block hκ hq V₀ s x i m M ∘ crop hf) -
            (fun z => Fold.Potential.Cell.value hκ hq V₀ s x (i+1) M (crop hg z) + c)) := by
  filter_upwards [uniform b h he ht hν ht' hL hR B E k r hr a ha]
    with s h₀ x hx i hi M hM _ v hv hf hg
  obtain ⟨c,hc⟩ := h₀ x hx i hi
  exact ⟨c,hc M hM v hv hf hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift
end
